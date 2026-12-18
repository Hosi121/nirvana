//! module integration suite.
#[path = "support"]
mod support {
    #[allow(dead_code)]
    pub mod module_fixture;
    #[allow(dead_code)]
    pub mod native;
}

#[path = "module/module_bindings.rs"]
mod module_bindings;
#[path = "module/module_catalog.rs"]
mod module_catalog;
#[path = "module/module_divide.rs"]
mod module_divide;
#[path = "module/module_emit.rs"]
mod module_emit;
#[path = "module/module_formatted.rs"]
mod module_formatted;
#[path = "module/module_ir.rs"]
mod module_ir;
#[path = "module/module_local_plan.rs"]
mod module_local_plan;
#[path = "module/module_memory_ssa.rs"]
mod module_memory_ssa;
#[path = "module/module_outline.rs"]
mod module_outline;
#[path = "module/module_posix.rs"]
mod module_posix;
#[path = "module/module_readable.rs"]
mod module_readable;
#[path = "module/module_readable_render.rs"]
mod module_readable_render;
#[path = "module/module_regions.rs"]
mod module_regions;
#[path = "module/module_sparse.rs"]
mod module_sparse;
#[path = "module/module_tail_dispatch.rs"]
mod module_tail_dispatch;
#[path = "module/module_trap.rs"]
mod module_trap;
#[path = "module/module_values.rs"]
mod module_values;

#[path = "module/module_region_source.rs"]
mod module_region_source;
#[path = "module/sqlite_complete.rs"]
mod sqlite_complete;

#[path = "module/bzip2_buffer.rs"]
mod bzip2_buffer;
#[path = "module/bzip2_decompress.rs"]
mod bzip2_decompress;
#[path = "module/bzip2_region.rs"]
mod bzip2_region;

#[path = "module/transfer.rs"]
mod transfer;
