import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0123
def c28213 : Cut := ⟨28213,[(61310060517579817,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(9518938776799473,10878787173485113),(-6996342021120067,-6458161865649292),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f28213 : AnnotatedLeaf := [⟨⟨26726188839711828,[0, 9, 6, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1127792138134267,[0, 9, 2, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25491591350534280,[0, 9, 2, 10, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18712021709547558,[0, 9, 7, 10, 1, 5, 4, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t28213 : CornerProof.Search := (.branch (2,1) .done .done)
def c28285 : Cut := ⟨28285,[(4716158501352293,9432317002704587),(318340698841279812,332489174345336692),(222838489188895868,226375608064910089),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-10878787173485114),(4305441243766194,11757260757951883),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f28285 : AnnotatedLeaf := [⟨⟨21799215832304776,[5, 2, 12, 1, 8]⟩,.terminal⟩,⟨⟨26243035898756835,[4, 11, 2, 7, 1, 9]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15702490180702845,[4, 11, 2, 7, 12, 1]⟩,(.cut 0 3 true (.side 11 true) .terminal .terminal)⟩,⟨⟨8312852126163478,[2, 3, 12, 1, 9, 5, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t28285 : CornerProof.Search := (.branch (1,3) .done .done)
def c28293 : Cut := ⟨28293,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(219301370312881648,226375608064910089),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-6458161865649292,-2152720621883098),(-2719696793371279,0),(0,4305441243766194)]⟩
def f28293 : AnnotatedLeaf := [⟨⟨12650017814881632,[0, 6, 2, 1, 9, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10584952517957101,[0, 6, 2, 7, 12, 1, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30655319485461892,[0, 6, 2, 7, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18167304219627308,[0, 6, 2, 12, 1, 8, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t28293 : CornerProof.Search := (.branch (0,0) .done .done)
def c28344 : Cut := ⟨28344,[(56593902016227524,58951981266903670),(367860363105478894,389083076361564214),(0,7074237752028440),(-10878787173485114,-2719696793371279),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f28344 : AnnotatedLeaf := [⟨⟨25724953281024621,[2, 1, 11, 8, 12, 9]⟩,.terminal⟩,⟨⟨2864649074517072,[2, 7, 1, 11, 8, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7493808050692341,[0, 6, 7, 1, 11, 4, 12]⟩,(.cut 0 2 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨35974183631693899,[0, 6, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t28344 : CornerProof.Search := (.branch (1,3) .done .done)
def c28345 : Cut := ⟨28345,[(56593902016227524,66026219018932111),(339563412097365133,382008838609535774),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-10952510739097199,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f28345 : AnnotatedLeaf := [⟨⟨26129034063947063,[2, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17896584361126,[0, 6, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32696417810787480,[4, 0, 9, 2, 10, 1, 11, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13214245578832265,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t28345 : CornerProof.Search := (.branch (2,3) .done .done)
def c28353 : Cut := ⟨28353,[(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-13598483966856393),(-12916323731298583,-8610882487532389),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f28353 : AnnotatedLeaf := [⟨⟨10533927598870122,[2, 7, 1, 11, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩,⟨⟨8337754806630273,[4, 9, 6, 2, 1, 11, 8]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13767531803045310,[9, 2, 7, 10, 1, 5, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨39418379829382228,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 3 7 true (.side 4 true) .terminal .terminal)⟩]
def t28353 : CornerProof.Search := (.branch (1,0) .done .done)
def c28379 : Cut := ⟨28379,[(66026219018932111,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-24477271140341506,-21757574346970227),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f28379 : AnnotatedLeaf := [⟨⟨13776086062040015,[4, 9, 2, 7, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨36591065848539905,[4, 9, 2, 7, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨170174817129847,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21520267310218167,[4, 9, 2, 7, 10, 1, 11, 3]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t28379 : CornerProof.Search := (.branch (1,1) .done .done)
def c28477 : Cut := ⟨28477,[(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,14148475504056880),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f28477 : AnnotatedLeaf := [⟨⟨55470675705714912,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1931931325892085,[4, 0, 9, 6, 2, 7, 10, 1, 3]⟩,(.rotate 8 .terminal)⟩,⟨⟨9276274488612007,[4, 0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5378712517708930,[4, 0, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t28477 : CornerProof.Search := (.branch (0,1) .done .done)
def cuts : List Cut := [c28213,c28285,c28293,c28344,c28345,c28353,c28379,c28477]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28213,t28213,c28213.box),(f28285,t28285,c28285.box),(f28293,t28293,c28293.box),(f28344,t28344,c28344.box),(f28345,t28345,c28345.box),(f28353,t28353,c28353.box),(f28379,t28379,c28379.box),(f28477,t28477,c28477.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28213 : FifthStrict.CornerKernel.rawCheck f28213 t28213 c28213.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28213 : StrictCut c28213 := physical c28213 f28213 t28213 check28213
theorem check28285 : FifthStrict.CornerKernel.rawCheck f28285 t28285 c28285.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28285 : StrictCut c28285 := physical c28285 f28285 t28285 check28285
theorem check28293 : FifthStrict.CornerKernel.rawCheck f28293 t28293 c28293.box = true := check_of_batch batchCheckOK 2 rfl
theorem area28293 : StrictCut c28293 := physical c28293 f28293 t28293 check28293
theorem check28344 : FifthStrict.CornerKernel.rawCheck f28344 t28344 c28344.box = true := check_of_batch batchCheckOK 3 rfl
theorem area28344 : StrictCut c28344 := physical c28344 f28344 t28344 check28344
theorem check28345 : FifthStrict.CornerKernel.rawCheck f28345 t28345 c28345.box = true := check_of_batch batchCheckOK 4 rfl
theorem area28345 : StrictCut c28345 := physical c28345 f28345 t28345 check28345
theorem check28353 : FifthStrict.CornerKernel.rawCheck f28353 t28353 c28353.box = true := check_of_batch batchCheckOK 5 rfl
theorem area28353 : StrictCut c28353 := physical c28353 f28353 t28353 check28353
theorem check28379 : FifthStrict.CornerKernel.rawCheck f28379 t28379 c28379.box = true := check_of_batch batchCheckOK 6 rfl
theorem area28379 : StrictCut c28379 := physical c28379 f28379 t28379 check28379
theorem check28477 : FifthStrict.CornerKernel.rawCheck f28477 t28477 c28477.box = true := check_of_batch batchCheckOK 7 rfl
theorem area28477 : StrictCut c28477 := physical c28477 f28477 t28477 check28477
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28213
  · exact area28285
  · exact area28293
  · exact area28344
  · exact area28345
  · exact area28353
  · exact area28379
  · exact area28477
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0123
