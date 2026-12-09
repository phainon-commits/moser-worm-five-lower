import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0816
def c17995 : Cut := ⟨17995,[(73100456770960552,75458536021636699),(33602629322135091,35371188760142201),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-14226235674883983,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f17995 : AnnotatedLeaf := [⟨⟨30092006619904999,[4, 0, 9, 5, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10734698347753976,[5, 2, 10, 1, 11, 7, 4, 0]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨31230889070268960,[4, 9, 5, 10, 1, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17995 : CornerProof.Search := (.branch (2,1) .done (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done .done))) .done))
def c18392 : Cut := ⟨18392,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]⟩
def f18392 : AnnotatedLeaf := [⟨⟨4046470362123211,[0, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨37019921231571507,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30991202444233217,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩]
def t18392 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))) .done)
def c18395 : Cut := ⟨18395,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-21757574346970227,-16318180760227671),(0,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]⟩
def f18395 : AnnotatedLeaf := [⟨⟨29761090940404294,[4, 0, 6, 2, 7, 10, 1]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨41211643665422913,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1084859432100728,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t18395 : CornerProof.Search := (.branch (1,3) (.branch (1,0) (.branch (0,0) .done .done) (.branch (0,0) (.branch (1,1) .done .done) .done)) .done)
def c18398 : Cut := ⟨18398,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-10878787173485114,-8159090380113836),(0,1076360310941548),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-2719696793371279,0),(0,4305441243766194)]⟩
def f18398 : AnnotatedLeaf := [⟨⟨24225896013980674,[0, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15913900780100647,[4, 0, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨31917797243846614,[4, 0, 6, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t18398 : CornerProof.Search := (.branch (1,3) (.branch (2,0) (.branch (2,1) (.branch (1,0) .done (.branch (1,1) .done .done)) .done) .done) .done)
def c18486 : Cut := ⟨18486,[(56593902016227524,58951981266903670),(309497901651244261,311266461089251372),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f18486 : AnnotatedLeaf := [⟨⟨45498064946954826,[0, 9, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21251053199843174,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5308475891129935,[0, 2, 7, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t18486 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (0,0) .done (.branch (0,3) .done (.branch (0,1) .done .done)))) .done)
def c18549 : Cut := ⟨18549,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f18549 : AnnotatedLeaf := [⟨⟨17212273548778100,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11379414802053397,[0, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨43465905687096437,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t18549 : CornerProof.Search := (.branch (0,0) .done (.branch (0,3) .done (.branch (1,0) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)))
def c18674 : Cut := ⟨18674,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-14958332363542032),(-10763603109415486,-9372499551171909),(-2719696793371279,-1359848396685640),(-4210028342348694,-2152720621883098)]⟩
def f18674 : AnnotatedLeaf := [⟨⟨9528545170977437,[0, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15964582256780541,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46564466610169957,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t18674 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))) .done))
def c18898 : Cut := ⟨18898,[(56593902016227524,58951981266903670),(360786125353450453,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(0,2152720621883097)]⟩
def f18898 : AnnotatedLeaf := [⟨⟨3260882539886086,[6, 7, 1, 10, 11]⟩,.terminal⟩,⟨⟨16644757865438599,[2, 1, 9, 8, 10, 11]⟩,.terminal⟩,⟨⟨52151953632603250,[6, 7, 12, 1, 8, 10, 0]⟩,(.rotate 6 .terminal)⟩]
def t18898 : CornerProof.Search := (.branch (2,3) .done (.branch (1,0) (.branch (0,1) .done (.branch (2,0) (.branch (1,3) .done .done) .done)) .done))
def cuts : List Cut := [c17995,c18392,c18395,c18398,c18486,c18549,c18674,c18898]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f17995,t17995,c17995.box),(f18392,t18392,c18392.box),(f18395,t18395,c18395.box),(f18398,t18398,c18398.box),(f18486,t18486,c18486.box),(f18549,t18549,c18549.box),(f18674,t18674,c18674.box),(f18898,t18898,c18898.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check17995 : FifthStrict.CornerKernel.rawCheck f17995 t17995 c17995.box = true := check_of_batch batchCheckOK 0 rfl
theorem area17995 : StrictCut c17995 := physical c17995 f17995 t17995 check17995
theorem check18392 : FifthStrict.CornerKernel.rawCheck f18392 t18392 c18392.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18392 : StrictCut c18392 := physical c18392 f18392 t18392 check18392
theorem check18395 : FifthStrict.CornerKernel.rawCheck f18395 t18395 c18395.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18395 : StrictCut c18395 := physical c18395 f18395 t18395 check18395
theorem check18398 : FifthStrict.CornerKernel.rawCheck f18398 t18398 c18398.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18398 : StrictCut c18398 := physical c18398 f18398 t18398 check18398
theorem check18486 : FifthStrict.CornerKernel.rawCheck f18486 t18486 c18486.box = true := check_of_batch batchCheckOK 4 rfl
theorem area18486 : StrictCut c18486 := physical c18486 f18486 t18486 check18486
theorem check18549 : FifthStrict.CornerKernel.rawCheck f18549 t18549 c18549.box = true := check_of_batch batchCheckOK 5 rfl
theorem area18549 : StrictCut c18549 := physical c18549 f18549 t18549 check18549
theorem check18674 : FifthStrict.CornerKernel.rawCheck f18674 t18674 c18674.box = true := check_of_batch batchCheckOK 6 rfl
theorem area18674 : StrictCut c18674 := physical c18674 f18674 t18674 check18674
theorem check18898 : FifthStrict.CornerKernel.rawCheck f18898 t18898 c18898.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18898 : StrictCut c18898 := physical c18898 f18898 t18898 check18898
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area17995
  · exact area18392
  · exact area18395
  · exact area18398
  · exact area18486
  · exact area18549
  · exact area18674
  · exact area18898
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0816
