import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0711
def c20517 : Cut := ⟨20517,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-5919981710178518,-5381801554707744),(2719696793371278,5439393586742556),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20517 : AnnotatedLeaf := [⟨⟨11015816073648091,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨36541259747065011,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21258814883584969,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3241703333629863,[0, 9, 2, 7, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t20517 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,0) .done .done))) .done)
def c20518 : Cut := ⟨20518,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(-5919981710178518,-5381801554707744),(0,2719696793371278),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20518 : AnnotatedLeaf := [⟨⟨23416043884312687,[0, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨14491528259847504,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4005202113285293,[0, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30144819780482449,[0, 9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t20518 : CornerProof.Search := (.branch (0,3) .done (.branch (1,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done))
def c20560 : Cut := ⟨20560,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(222838489188895868,226375608064910089),(-19037877553598949,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]⟩
def f20560 : AnnotatedLeaf := [⟨⟨26181143351637685,[2, 7, 12, 1, 5, 0, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4149652797513788,[0, 2, 1, 9, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨9478004911267957,[0, 2, 7, 1, 9, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨32248792977508504,[2, 7, 12, 1, 9, 8, 4, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t20560 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done))
def c20996 : Cut := ⟨20996,[(4716158501352293,9432317002704587),(99039328528398163,113187804032455044),(0,7074237752028440),(-16318180760227671,-10878787173485114),(12916323731298582,15069044353181679),(-10878787173485114,-5439393586742557),(8610882487532388,17221764975064777),(-5439393586742557,0),(0,4305441243766194)]⟩
def f20996 : AnnotatedLeaf := [⟨⟨20240234170595515,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨14255356382420124,[0, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22273952396500915,[4, 0, 5, 10, 1]⟩,.terminal⟩,⟨⟨15288051088411381,[4, 0, 5, 1, 11]⟩,.terminal⟩]
def t20996 : CornerProof.Search := (.branch (0,1) (.branch (2,1) (.branch (1,3) .done (.branch (2,0) .done .done)) .done) .done)
def c20998 : Cut := ⟨20998,[(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f20998 : AnnotatedLeaf := [⟨⟨1491156248141178,[9, 2, 10, 1, 6, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20692846437549408,[7, 0, 2, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8070058106590798,[7, 9, 2, 5, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41803533245646550,[0, 2, 5, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20998 : CornerProof.Search := (.branch (2,0) (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done)
def c21045 : Cut := ⟨21045,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-4305441243766195,0)]⟩
def f21045 : AnnotatedLeaf := [⟨⟨35686936517099772,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨995535830720531,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨6636370174231840,[0, 9, 2, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28738751515875791,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21045 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (0,0) .done (.branch (1,0) .done .done)) .done))
def c21111 : Cut := ⟨21111,[(56593902016227524,58951981266903670),(7074237752028440,21222713256085320),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f21111 : AnnotatedLeaf := [⟨⟨1080369019013066,[5, 6, 12, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨41513290228835765,[5, 6, 12, 1, 7, 8, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨14553892147440764,[5, 6, 12, 1, 4, 11]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14910042642638340,[2, 1, 7, 10, 11]⟩,.terminal⟩]
def t21111 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done)))
def c21267 : Cut := ⟨21267,[(16506554754733027,18864634005409174),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f21267 : AnnotatedLeaf := [⟨⟨53079721960338786,[9, 2, 5, 1, 6, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨6108815618832713,[0, 2, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12269001816979635,[9, 5, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨600054641776801,[9, 2, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t21267 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done (.branch (2,1) .done (.branch (1,0) .done .done))))
def cuts : List Cut := [c20517,c20518,c20560,c20996,c20998,c21045,c21111,c21267]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f20517,t20517,c20517.box),(f20518,t20518,c20518.box),(f20560,t20560,c20560.box),(f20996,t20996,c20996.box),(f20998,t20998,c20998.box),(f21045,t21045,c21045.box),(f21111,t21111,c21111.box),(f21267,t21267,c21267.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check20517 : FifthStrict.CornerKernel.rawCheck f20517 t20517 c20517.box = true := check_of_batch batchCheckOK 0 rfl
theorem area20517 : StrictCut c20517 := physical c20517 f20517 t20517 check20517
theorem check20518 : FifthStrict.CornerKernel.rawCheck f20518 t20518 c20518.box = true := check_of_batch batchCheckOK 1 rfl
theorem area20518 : StrictCut c20518 := physical c20518 f20518 t20518 check20518
theorem check20560 : FifthStrict.CornerKernel.rawCheck f20560 t20560 c20560.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20560 : StrictCut c20560 := physical c20560 f20560 t20560 check20560
theorem check20996 : FifthStrict.CornerKernel.rawCheck f20996 t20996 c20996.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20996 : StrictCut c20996 := physical c20996 f20996 t20996 check20996
theorem check20998 : FifthStrict.CornerKernel.rawCheck f20998 t20998 c20998.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20998 : StrictCut c20998 := physical c20998 f20998 t20998 check20998
theorem check21045 : FifthStrict.CornerKernel.rawCheck f21045 t21045 c21045.box = true := check_of_batch batchCheckOK 5 rfl
theorem area21045 : StrictCut c21045 := physical c21045 f21045 t21045 check21045
theorem check21111 : FifthStrict.CornerKernel.rawCheck f21111 t21111 c21111.box = true := check_of_batch batchCheckOK 6 rfl
theorem area21111 : StrictCut c21111 := physical c21111 f21111 t21111 check21111
theorem check21267 : FifthStrict.CornerKernel.rawCheck f21267 t21267 c21267.box = true := check_of_batch batchCheckOK 7 rfl
theorem area21267 : StrictCut c21267 := physical c21267 f21267 t21267 check21267
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20517
  · exact area20518
  · exact area20560
  · exact area20996
  · exact area20998
  · exact area21045
  · exact area21111
  · exact area21267
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0711
