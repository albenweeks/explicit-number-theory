import JacobsthalFormal.MasterManuscriptCoreV248
import JacobsthalFormal.BJSLockBRound31CubeBridgeV248

set_option autoImplicit false

namespace JacobsthalFormal.MasterManuscriptV248
open BJSLockBRound28V248 BJSLockBRound31V248

theorem lockB_of_cube_bridge_v248 (hbridge : CanonicalHarmonicCubeBridge) : LockB :=
  fun {_ _} hD hz hs => bjsPrimeSeven_lockB_fasttrack150_of_cube_bridge_v248 hbridge hD hz hs

theorem masterManuscriptAnalytic_v248 (hbridge : CanonicalHarmonicCubeBridge) : AnalyticBundle :=
  ⟨theta32_contraction_v248, subcubic_cutoff_ten_upper_v248, subcubic_cutoff_ten_lower_v248,
    lockB_of_cube_bridge_v248 hbridge, theta74_support_v248 hbridge⟩

theorem masterManuscriptComplete_v248 (hdag : FiniteProofDAG)
    (hbridge : CanonicalHarmonicCubeBridge) : ManuscriptBundle :=
  ⟨masterManuscriptAnalytic_v248 hbridge, hdag⟩

end JacobsthalFormal.MasterManuscriptV248

