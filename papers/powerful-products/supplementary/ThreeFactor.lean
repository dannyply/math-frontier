import Primes
import Soundness
namespace E137Cert
set_option maxRecDepth 4096
def ThreeFactor : List ℕ := [48,
  9408,
  354079488,
  68689595568,
  2585064237799728,
  70892520064659048,
  501489136705686528,
  15796198853361763368,
  3035920379701715906412,
  18873042157456379352768,
  3661272892239080929050288,
  137788343929239264227213170608,
  26730228454204365035835498694848,
  1005965416935259005706408914025525248]
theorem ThreeFactor_size : ThreeFactor.length = 14 := by decide +kernel
theorem ThreeFactor_hits : ∀ x ∈ ThreeFactor, Hit 3 (x - 1) := by
  intro x hx
  simp only [ThreeFactor, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨47, p47, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨457, p457, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨68689595567, p68689595567, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨313, p313, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨17, p17, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨501489136705686527, p501489136705686527, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1236940513, p1236940513, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨37, p37, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨156623, p156623, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨72228769, p72228769, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨23, p23, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨103136378329, p103136378329, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact ⟨1005965416935259005706408914025525247, p1005965416935259005706408914025525247, by decide +kernel, by decide +kernel, by decide +kernel⟩
#print axioms ThreeFactor_hits
end E137Cert
