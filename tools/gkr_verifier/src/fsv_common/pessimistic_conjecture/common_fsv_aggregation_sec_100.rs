use non_determinism_source::CSRBasedSource;
use riscv_common::zksync_os_finish_success_extended;
use verifier_common::errors::PanicErrorCreator;

#[no_mangle]
extern "C" fn eh_personality() {}

#[link_section = ".init.rust"]
#[export_name = "_start_rust"]
unsafe extern "C" fn start_rust() -> ! {
    main()
}

// Multi-batch aggregation: verifies several final unified-layer proofs of this soundness mode
// whose recursion chains are in the accepted set read from the ND source, and outputs the keccak
// of their outputs and a chain committing to that set (`full_statement_verifier::aggregation`).
unsafe fn workload() -> ! {
    let Ok(regs) = full_statement_verifier::aggregation::verify_aggregated_unified_recursion_layers::<
        CSRBasedSource,
        PanicErrorCreator,
        { full_statement_verifier::verifier_common::USE_REDUCED_BLAKE2_ROUNDS },
    >(&mut CSRBasedSource, |nd_source| {
        full_statement_verifier::pessimistic_conjecture::verify_unified_circuit_recursion_layer::<
            CSRBasedSource,
            PanicErrorCreator,
            { full_statement_verifier::verifier_common::USE_REDUCED_BLAKE2_ROUNDS },
        >(nd_source)
    });
    zksync_os_finish_success_extended(&regs);
}

#[inline(never)]
fn main() -> ! {
    riscv_common::boot_sequence::init();
    unsafe { workload() }
}
