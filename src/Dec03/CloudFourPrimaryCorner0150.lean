import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0150
def c2278 : Cut := ⟨2278,[(4716158501352293,9432317002704587),(367860363105478894,382008838609535774),(14148475504056880,21222713256085320),(8159090380113834,10878787173485113),(8610882487532388,12988928963051199),(5439393586742556,10878787173485113),(10475052076970304,17221764975064777),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f2278 : AnnotatedLeaf := [⟨⟨41538909482870528,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨2181932807766784,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨28336751747290624,[9, 3, 1, 4, 12]⟩,.terminal⟩]
def t2278 : CornerProof.Search := (.branch (2,0) .done (.branch (0,0) (.branch (2,1) (.branch (2,3) .done .done) .done) .done))
def c2341 : Cut := ⟨2341,[(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(-11291852287275953,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(8159090380113834,9518938776799473),(-8610882487532389,-4305441243766195)]⟩
def f2341 : AnnotatedLeaf := [⟨⟨7185017500567808,[10, 11, 1, 0, 9, 2]⟩,.terminal⟩,⟨⟨4970844400130304,[10, 11, 3, 4, 0, 9, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨59901732137229824,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t2341 : CornerProof.Search := (.branch (0,3) .done (.branch (2,0) (.branch (2,3) (.branch (0,0) .done .done) .done) .done))
def c2367 : Cut := ⟨2367,[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(5439393586742556,6799241983428195),(-11250079779436226,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(8159090380113834,8839014578456653),(-8610882487532389,-4305441243766195)]⟩
def f2367 : AnnotatedLeaf := [⟨⟨7185017500567808,[10, 11, 1, 0, 9, 2]⟩,.terminal⟩,⟨⟨4970844400130304,[10, 11, 3, 4, 0, 9, 2]⟩,(.cut 2 6 true (.side 4 true) .terminal .terminal)⟩,⟨⟨59901732137229824,[0, 2, 10, 11, 4]⟩,.terminal⟩]
def t2367 : CornerProof.Search := (.branch (2,3) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done)
def c2809 : Cut := ⟨2809,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f2809 : AnnotatedLeaf := [⟨⟨26575544854964224,[0, 6, 2, 1, 8, 4]⟩,.terminal⟩,⟨⟨36475561283760896,[6, 2, 10, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨9006487899202816,[4, 0, 9, 6, 2, 10, 1]⟩,.terminal⟩]
def t2809 : CornerProof.Search := (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done)))
def c3693 : Cut := ⟨3693,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3693 : AnnotatedLeaf := [⟨⟨58631411026781440,[6, 2, 7, 1, 8, 5, 0]⟩,.terminal⟩,⟨⟨8628562911764224,[5, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨4797620099382272,[9, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩]
def t3693 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,0) .done (.branch (1,3) .done .done))) .done)
def c4116 : Cut := ⟨4116,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4116 : AnnotatedLeaf := [⟨⟨51078471723571456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9957934106398208,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11021188207958272,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4116 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)
def c4125 : Cut := ⟨4125,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f4125 : AnnotatedLeaf := [⟨⟨51078471723571456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9957934106398208,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11021188207958272,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4125 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)
def c4126 : Cut := ⟨4126,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-6458161865649292,-4305441243766195),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4126 : AnnotatedLeaf := [⟨⟨51078471723571456,[6, 2, 7, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨9957934106398208,[4, 0, 6, 2, 7, 1]⟩,.terminal⟩,⟨⟨11021188207958272,[6, 2, 7, 1, 3, 5, 4, 0]⟩,.terminal⟩]
def t4126 : CornerProof.Search := (.branch (0,1) (.branch (0,0) .done (.branch (1,0) (.branch (0,3) .done .done) .done)) .done)
def cuts : List Cut := [c2278,c2341,c2367,c2809,c3693,c4116,c4125,c4126]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2278,t2278,c2278.box),(f2341,t2341,c2341.box),(f2367,t2367,c2367.box),(f2809,t2809,c2809.box),(f3693,t3693,c3693.box),(f4116,t4116,c4116.box),(f4125,t4125,c4125.box),(f4126,t4126,c4126.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2278 : FifthStrict.CornerKernel.rawCheck f2278 t2278 c2278.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2278 : StrictCut c2278 := physical c2278 f2278 t2278 check2278
theorem check2341 : FifthStrict.CornerKernel.rawCheck f2341 t2341 c2341.box = true := check_of_batch batchCheckOK 1 rfl
theorem area2341 : StrictCut c2341 := physical c2341 f2341 t2341 check2341
theorem check2367 : FifthStrict.CornerKernel.rawCheck f2367 t2367 c2367.box = true := check_of_batch batchCheckOK 2 rfl
theorem area2367 : StrictCut c2367 := physical c2367 f2367 t2367 check2367
theorem check2809 : FifthStrict.CornerKernel.rawCheck f2809 t2809 c2809.box = true := check_of_batch batchCheckOK 3 rfl
theorem area2809 : StrictCut c2809 := physical c2809 f2809 t2809 check2809
theorem check3693 : FifthStrict.CornerKernel.rawCheck f3693 t3693 c3693.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3693 : StrictCut c3693 := physical c3693 f3693 t3693 check3693
theorem check4116 : FifthStrict.CornerKernel.rawCheck f4116 t4116 c4116.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4116 : StrictCut c4116 := physical c4116 f4116 t4116 check4116
theorem check4125 : FifthStrict.CornerKernel.rawCheck f4125 t4125 c4125.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4125 : StrictCut c4125 := physical c4125 f4125 t4125 check4125
theorem check4126 : FifthStrict.CornerKernel.rawCheck f4126 t4126 c4126.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4126 : StrictCut c4126 := physical c4126 f4126 t4126 check4126
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2278
  · exact area2341
  · exact area2367
  · exact area2809
  · exact area3693
  · exact area4116
  · exact area4125
  · exact area4126
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0150
