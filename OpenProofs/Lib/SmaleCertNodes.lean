import OpenProofs.Lib.SmaleCertDefs

set_option maxRecDepth 100000
namespace OpenProofs.Lib.SmaleCert
noncomputable section

theorem nodesF_ok : allF WF = true := by decide +kernel
theorem nodesQ_ok : allQ WQ KQ = true := by decide +kernel
theorem nodupF : WF.Nodup ∧ WF.length = 102 := by decide +kernel
theorem nodupQ : WQ.Nodup ∧ WQ.length = 79 := by decide +kernel
theorem poles_ok : polesOut PL = true := by decide +kernel
theorem origin_ok : qIn OFF OFF 0 = true := by decide +kernel
theorem data_ok : dataGo PL 0 0 0 0 = true := by decide +kernel
theorem lens_ok : XI.length = 80 ∧ PL.length = 51 ∧ KQ.length = 79 := by decide +kernel
theorem xi_bound_ok : xiBound XI = true := by decide +kernel
end
end OpenProofs.Lib.SmaleCert
