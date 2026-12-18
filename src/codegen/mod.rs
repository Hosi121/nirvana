//! C emission, runtime adapters and source layout.

pub mod address_types;
mod c_tokens;
pub mod effects_emit;
pub mod effects_readable;
pub mod emit;
pub mod goto_layout;
pub mod loop_labels;
pub mod module_emit;
pub mod module_outline;
pub mod module_readable;
pub mod module_region;
pub mod module_switch_keys;
pub mod module_tail_dispatch;
pub mod presentation;
pub mod readable;
