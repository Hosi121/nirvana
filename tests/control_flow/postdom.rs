use nirvana::cfg::{Cfg, Flow, Instruction};
use nirvana::postdom::{PostDomError, PostDomNode, PostDominators};

fn cfg(flows: &[Flow]) -> Cfg {
    Cfg::build(
        0,
        flows
            .iter()
            .enumerate()
            .map(|(address, &flow)| Instruction::new(address as u64, 1, flow))
            .collect(),
    )
    .unwrap()
}

#[test]
fn finds_the_real_join_of_a_diamond() {
    let cfg = cfg(&[Flow::Branch(2), Flow::Jump(3), Flow::Next, Flow::Return]);
    let postdom = PostDominators::compute(&cfg).unwrap();
    let join = PostDomNode::Block(cfg.block_at(3).unwrap());
    assert_eq!(postdom.immediate_post_dominator(cfg.entry()), Some(join));
    assert!(!postdom.post_dominates(PostDomNode::Block(cfg.block_at(1).unwrap()), cfg.entry()));
    assert!(postdom.post_dominates(PostDomNode::Exit, cfg.entry()));
}

#[test]
fn distinct_returns_meet_at_the_virtual_exit() {
    let cfg = cfg(&[Flow::Branch(2), Flow::Return, Flow::Return]);
    let postdom = PostDominators::compute(&cfg).unwrap();
    assert_eq!(
        postdom.immediate_post_dominator(cfg.entry()),
        Some(PostDomNode::Exit)
    );
}

#[test]
fn loops_with_an_exit_use_finite_exit_paths_without_claiming_termination() {
    let cfg = cfg(&[Flow::Branch(0), Flow::Return]);
    let postdom = PostDominators::compute(&cfg).unwrap();
    assert_eq!(
        postdom.immediate_post_dominator(cfg.entry()),
        Some(PostDomNode::Block(cfg.block_at(1).unwrap()))
    );
}

#[test]
fn refuses_to_invent_an_exit_for_an_infinite_loop() {
    let cfg = cfg(&[Flow::Jump(0)]);
    assert!(
        matches!(PostDominators::compute(&cfg), Err(PostDomError::NoExitPath(blocks)) if blocks.contains(&cfg.entry()))
    );
}

#[test]
fn detects_a_non_exiting_arm_even_when_the_other_arm_returns() {
    let cfg = cfg(&[Flow::Branch(2), Flow::Return, Flow::Jump(2)]);
    let Err(PostDomError::NoExitPath(blocks)) = PostDominators::compute(&cfg) else {
        panic!("expected a non-exiting region")
    };
    assert_eq!(blocks.len(), 1);
    assert!(blocks.contains(&cfg.block_at(2).unwrap()));
}

#[test]
fn ignores_an_unreachable_infinite_loop() {
    let cfg = cfg(&[Flow::Return, Flow::Jump(1)]);
    let postdom = PostDominators::compute(&cfg).unwrap();
    assert_eq!(postdom.post_dominators(cfg.block_at(1).unwrap()), None);
}

#[test]
fn unresolved_edges_are_still_errors() {
    let cfg = cfg(&[Flow::IndirectJump]);
    assert!(matches!(
        PostDominators::compute(&cfg),
        Err(PostDomError::Unresolved(_))
    ));
}

#[test]
fn common_post_dominator_handles_real_joins_distinct_returns_and_empty_input() {
    let graph = cfg(&[Flow::Branch(2), Flow::Jump(3), Flow::Next, Flow::Return]);
    let postdom = PostDominators::compute(&graph).unwrap();
    let arms = [graph.block_at(1).unwrap(), graph.block_at(2).unwrap()];
    assert_eq!(
        postdom.nearest_common_post_dominator(&arms),
        Some(PostDomNode::Block(graph.block_at(3).unwrap()))
    );
    assert_eq!(
        postdom.nearest_common_post_dominator(&[arms[0]]),
        Some(PostDomNode::Block(arms[0]))
    );
    assert_eq!(postdom.nearest_common_post_dominator(&[]), None);
    let graph = cfg(&[Flow::Branch(2), Flow::Return, Flow::Return]);
    let postdom = PostDominators::compute(&graph).unwrap();
    assert_eq!(
        postdom.nearest_common_post_dominator(&[
            graph.block_at(1).unwrap(),
            graph.block_at(2).unwrap()
        ]),
        Some(PostDomNode::Exit)
    );
}

#[test]
fn common_post_dominator_does_not_include_unreachable_blocks() {
    let graph = cfg(&[Flow::Return, Flow::Return]);
    let postdom = PostDominators::compute(&graph).unwrap();
    assert_eq!(
        postdom.nearest_common_post_dominator(&[graph.entry(), graph.block_at(1).unwrap()]),
        None
    );
}

#[test]
fn a_foreign_block_index_cannot_alias_the_virtual_exit() {
    let small = cfg(&[Flow::Return]);
    let other = cfg(&[Flow::Jump(1), Flow::Return]);
    let foreign = other.block_at(1).unwrap();
    assert_eq!(foreign.index(), small.blocks().len());
    let post = PostDominators::compute(&small).unwrap();
    assert_eq!(post.post_dominators(foreign), None);
    assert_eq!(post.immediate_post_dominator(foreign), None);
    assert!(!post.post_dominates(PostDomNode::Exit, foreign));
    assert!(!post.post_dominates(PostDomNode::Block(foreign), small.entry()));
    assert_eq!(
        post.nearest_common_post_dominator(&[small.entry(), foreign]),
        None
    );
}

#[test]
fn deep_chain_in_reverse_address_order_supports_ancestry_and_joins() {
    use nirvana::analysis::ControlFlowAnalysis;
    const N: u64 = 8192;
    let code = std::iter::once(Instruction::new(0, 1, Flow::Return))
        .chain((1..N).map(|i| Instruction::new(i, 1, Flow::Jump(i - 1))))
        .collect();
    let graph = Cfg::build(N - 1, code).unwrap();
    let first = graph.entry();
    let last = graph.block_at(0).unwrap();
    let middle = graph.block_at(N / 2).unwrap();
    let forward = ControlFlowAnalysis::compute(&graph).unwrap();
    let backward = PostDominators::compute(&graph).unwrap();
    assert!(forward.dominates(first, last));
    assert!(!forward.dominates(last, first));
    assert_eq!(forward.dominators(last).unwrap().len(), N as usize);
    assert_eq!(
        backward.post_dominators(first).unwrap().len(),
        N as usize + 1
    );
    assert_eq!(
        backward.nearest_common_post_dominator(&[first, middle, last]),
        Some(PostDomNode::Block(last))
    );
    for i in 1..N {
        let here = graph.block_at(i).unwrap();
        let next = graph.block_at(i - 1).unwrap();
        assert_eq!(forward.immediate_dominator(next), Some(here));
        assert_eq!(
            backward.immediate_post_dominator(here),
            Some(PostDomNode::Block(next))
        );
        assert!(backward.post_dominates(PostDomNode::Block(next), here));
        assert!(!backward.post_dominates(PostDomNode::Block(here), next));
    }
}
