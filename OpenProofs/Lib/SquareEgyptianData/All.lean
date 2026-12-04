import OpenProofs.Lib.SquareEgyptianData.Part001
import OpenProofs.Lib.SquareEgyptianData.Part002
import OpenProofs.Lib.SquareEgyptianData.Part003
import OpenProofs.Lib.SquareEgyptianData.Part004
import OpenProofs.Lib.SquareEgyptianData.Part005

/-! Assembled interval of finite square-Egyptian certificates. -/
namespace OpenProofs.Lib.SquareEgyptianData
open OpenProofs.Lib.SquareEgyptianCertificates

lemma ae_cover_8543_28543 : ∀ m : ℕ, 8543 ≤ m → m < 28543 → ae_case m :=
  ae_interval_combine ae_cover_8543_18543 ae_cover_18543_28543

lemma ae_cover_38543_54534 : ∀ m : ℕ, 38543 ≤ m → m < 54534 → ae_case m :=
  ae_interval_combine ae_cover_38543_48543 ae_cover_48543_54534

lemma ae_cover_28543_54534 : ∀ m : ℕ, 28543 ≤ m → m < 54534 → ae_case m :=
  ae_interval_combine ae_cover_28543_38543 ae_cover_38543_54534

lemma ae_cover_8543_54534 : ∀ m : ℕ, 8543 ≤ m → m < 54534 → ae_case m :=
  ae_interval_combine ae_cover_8543_28543 ae_cover_28543_54534

lemma ae_base : ∀ m : ℕ, 8543 ≤ m → m < 54534 → ae_case m :=
  ae_cover_8543_54534

end OpenProofs.Lib.SquareEgyptianData
