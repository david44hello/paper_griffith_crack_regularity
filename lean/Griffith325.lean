module
-- Copyright (C) Dave Goel 2026--now. See LICENSE.

public import Griffith325.Defs
public import Griffith325.Witness
public import Griffith325.Paper.Statements
public import Griffith325.Kernels.GiaquintaIter
public import Griffith325.Kernels.Lemma42_AffineAC
public import Griffith325.Kernels.Lemma43_GoodCone
public import Griffith325.Kernels.Lemma44_Antipodal
public import Griffith325.Kernels.Lemma51_Nitsche
public import Griffith325.Kernels.Lemma52_AffineNorm
public import Griffith325.Kernels.Lemma63_Bilat
public import Griffith325.Kernels.Lemma91_DAG
public import Griffith325.Kernels.Prop53_SVDBound
public import Griffith325.Proofs.Sec2_RadialFlat
public import Griffith325.Proofs.Sec2_ConeTrace
public import Griffith325.Proofs.Sec3_Existence
public import Griffith325.Proofs.Sec3_LowerDens
public import Griffith325.Proofs.Sec3_Equiv
public import Griffith325.Proofs.Sec4_LocalSep
public import Griffith325.Proofs.Sec5_HoleFilling
public import Griffith325.Proofs.Sec6_Scaling
public import Griffith325.Proofs.Sec6_Jump
public import Griffith325.Proofs.Sec6_EtaScale
public import Griffith325.Proofs.Sec7_Stopping
public import Griffith325.Proofs.Sec8_Decay
public import Griffith325.Proofs.Sec9_JointInit
public import Griffith325.Proofs.Sec9_Step2
public import Griffith325.Proofs.Sec9_Step3
public import Griffith325.Proofs.Sec9_Main

@[expose] public section

namespace Griffith325

/-!
# Griffith325 — Library entry point

*Energy-Minimizing Griffith Cracks Are Regular Almost Everywhere in Every Dimension,
Solving Labourie and Lemenant's (2023) Open Problem* (`N ≥ 2`)

For `ext : PublishedExternalInputs N hN CE`, including steps from this paper, the main implications are:
- `Griffith325.theorem_1_1_main hN ext α hα0 hα1 : Theorem_1_1_Statement N hN CE α hα0 hα1`
- `Griffith325.corollary_1_2_partial_reg hN ext : Corollary_1_2_Statement N hN CE`
-/

end Griffith325
