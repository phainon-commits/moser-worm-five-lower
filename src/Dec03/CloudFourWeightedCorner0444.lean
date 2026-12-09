import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0444
def c18820 : Cut := ⟨18820,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f18820 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 8, 5, 12, 0, 6]⟩,(.rotate 8 .terminal)⟩]
def t18820 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (2,1) .done .done) .done))
def c19835 : Cut := ⟨19835,[(0,9432317002704587),(374934600857507334,382008838609535774),(0,7074237752028440),(16318180760227669,21757574346970226),(8610882487532388,11864746909250439),(10878787173485113,16318180760227669),(12916323731298582,15534342575738733),(-5439393586742557,0),(4305441243766194,8354608933760558)]⟩
def f19835 : AnnotatedLeaf := [⟨⟨72057594037927936,[12, 0, 6, 10, 1, 8]⟩,(.rotate 5 .terminal)⟩]
def t19835 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (2,1) .done .done)))
def c20365 : Cut := ⟨20365,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f20365 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t20365 : CornerProof.Search := (.branch (1,0) (.branch (2,1) (.branch (1,3) .done .done) .done) .done)
def c21259 : Cut := ⟨21259,[(9432317002704587,11790396253380733),(113187804032455044,134410517288540364),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(-5439393586742557,-4079545190056918),(3229080932824645,4305441243766194)]⟩
def f21259 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 12, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t21259 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (2,1) .done .done) .done))
def c26025 : Cut := ⟨26025,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(0,2152720621883097)]⟩
def f26025 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t26025 : CornerProof.Search := (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c26998 : Cut := ⟨26998,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-16318180760227671),(-2152720621883098,0),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f26998 : AnnotatedLeaf := [⟨⟨72057594037927936,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t26998 : CornerProof.Search := (.branch (2,1) .done (.branch (1,3) (.branch (0,0) .done .done) .done))
def c27294 : Cut := ⟨27294,[(66026219018932111,68384298269608258),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-12238635570170754,-10878787173485114),(-12916323731298583,-11839963420357035),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2334916086680176)]⟩
def f27294 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 7, 10, 1, 11, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t27294 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c27394 : Cut := ⟨27394,[(67205258644270184,68384298269608258),(343100530973379353,343984810692382908),(0,3537118876014220),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f27394 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t27394 : CornerProof.Search := (.branch (2,0) (.branch (2,3) .done (.branch (1,0) .done .done)) .done)
def cuts : List Cut := [c18820,c19835,c20365,c21259,c26025,c26998,c27294,c27394]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18820,t18820,c18820.box),(f19835,t19835,c19835.box),(f20365,t20365,c20365.box),(f21259,t21259,c21259.box),(f26025,t26025,c26025.box),(f26998,t26998,c26998.box),(f27294,t27294,c27294.box),(f27394,t27394,c27394.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18820 : FifthStrict.CornerKernel.rawCheck f18820 t18820 c18820.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18820 : StrictCut c18820 := physical c18820 f18820 t18820 check18820
theorem check19835 : FifthStrict.CornerKernel.rawCheck f19835 t19835 c19835.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19835 : StrictCut c19835 := physical c19835 f19835 t19835 check19835
theorem check20365 : FifthStrict.CornerKernel.rawCheck f20365 t20365 c20365.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20365 : StrictCut c20365 := physical c20365 f20365 t20365 check20365
theorem check21259 : FifthStrict.CornerKernel.rawCheck f21259 t21259 c21259.box = true := check_of_batch batchCheckOK 3 rfl
theorem area21259 : StrictCut c21259 := physical c21259 f21259 t21259 check21259
theorem check26025 : FifthStrict.CornerKernel.rawCheck f26025 t26025 c26025.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26025 : StrictCut c26025 := physical c26025 f26025 t26025 check26025
theorem check26998 : FifthStrict.CornerKernel.rawCheck f26998 t26998 c26998.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26998 : StrictCut c26998 := physical c26998 f26998 t26998 check26998
theorem check27294 : FifthStrict.CornerKernel.rawCheck f27294 t27294 c27294.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27294 : StrictCut c27294 := physical c27294 f27294 t27294 check27294
theorem check27394 : FifthStrict.CornerKernel.rawCheck f27394 t27394 c27394.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27394 : StrictCut c27394 := physical c27394 f27394 t27394 check27394
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18820
  · exact area19835
  · exact area20365
  · exact area21259
  · exact area26025
  · exact area26998
  · exact area27294
  · exact area27394
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0444
