import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0609
def c11505 : Cut := ⟨11505,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(-7534522176590841,-6996342021120067),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11505 : AnnotatedLeaf := [⟨⟨139375744082574,[6, 2, 7, 1, 11, 4, 0]⟩,.terminal⟩,⟨⟨14955686243500659,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8091418435513255,[0, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3182830625159044,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33145224212245878,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12543058777426523,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩]
def t11505 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,0) .done .done)) .done)
def c11619 : Cut := ⟨11619,[(68384298269608258,69563337894946331),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-8159090380113836),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11619 : AnnotatedLeaf := [⟨⟨3612592777342333,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23097461745272246,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1675526987587075,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28795490717546414,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13625677277867206,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1250844532312659,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t11619 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) (.branch (1,0) .done .done) .done))
def c12190 : Cut := ⟨12190,[(73100456770960552,74279496396298625),(346637649849393573,350174768725407793),(0,14148475504056880),(-19717801751941769,-19037877553598949),(-7534522176590841,-6996342021120067),(-17678029156913310,-16998104958570491),(-9687242798473938,-8610882487532389),(-5439393586742557,-1359848396685640),(-4305441243766195,0)]⟩
def f12190 : AnnotatedLeaf := [⟨⟨28700287215497188,[4, 9, 6, 2, 7, 10, 1, 11, 3]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨296247576121965,[4, 9, 6, 2, 10, 1, 3]⟩,(.rotate 6 .terminal)⟩,⟨⟨6924934530695547,[4, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8353694090546651,[2, 7, 1, 8, 4, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18576832458472390,[4, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9205598166594192,[4, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t12190 : CornerProof.Search := (.branch (1,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done)
def c12418 : Cut := ⟨12418,[(0,9432317002704587),(433297062311741966,435065621749749076),(0,14148475504056880),(-16318180760227671,-10878787173485114),(10225422953944710,10763603109415485),(-10198862975142295,-9518938776799475),(10763603109415485,12916323731298582),(-5439393586742557,0),(0,6458161865649291)]⟩
def f12418 : AnnotatedLeaf := [⟨⟨5959770760684756,[0, 6, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9113793837428516,[4, 0, 6, 10, 1]⟩,.terminal⟩,⟨⟨9275282687887669,[0, 2, 6, 10, 1, 11, 7, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21868770167325043,[8, 0, 6, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23412215080637438,[8, 9, 6, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2427761503964512,[4, 0, 6, 1, 11]⟩,.terminal⟩]
def t12418 : CornerProof.Search := (.branch (2,3) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c12469 : Cut := ⟨12469,[(0,4716158501352293),(367860363105478894,382008838609535774),(219301370312881648,226375608064910089),(16318180760227669,21757574346970226),(0,8610882487532388),(10878787173485113,16318180760227669),(8610882487532388,12916323731298582),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f12469 : AnnotatedLeaf := [⟨⟨4062811223027503,[0, 2, 12, 1, 8, 5, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨1365293898518770,[0, 2, 12, 3, 8, 5]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨8614561468668150,[0, 6, 12, 9, 8]⟩,.terminal⟩,⟨⟨5104004114470410,[0, 11, 6, 12, 1, 4]⟩,(.cut 2 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5482287892688554,[0, 6, 12, 1, 8, 10]⟩,(.rotate 3 .terminal)⟩,⟨⟨47428635440554547,[0, 6, 12, 1, 8, 5, 10]⟩,(.rotate 3 .terminal)⟩]
def t12469 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (1,0) .done .done) .done))
def c12820 : Cut := ⟨12820,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,14148475504056880),(-14278408165199213,-13598483966856393),(-9149062643003164,-8610882487532389),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f12820 : AnnotatedLeaf := [⟨⟨3310989805462885,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨21973548228150917,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨366541704294461,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5276137734686268,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20423225851383488,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20707150713949915,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t12820 : CornerProof.Search := (.branch (1,0) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)
def c12825 : Cut := ⟨12825,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12825 : AnnotatedLeaf := [⟨⟨268721502873161,[12, 0, 6, 2, 1]⟩,.terminal⟩,⟨⟨4706244023842979,[9, 6, 2, 7, 1, 5, 12]⟩,.terminal⟩,⟨⟨42510898104224017,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20102079566596397,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3738368367248445,[0, 6, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨731282473142934,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t12825 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) .done (.branch (0,1) .done .done)))
def c12833 : Cut := ⟨12833,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f12833 : AnnotatedLeaf := [⟨⟨22527662429307252,[2, 7, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6661296186409882,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨698467301434156,[0, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4375578502923011,[2, 7, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨3432719008225155,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34361870609628477,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t12833 : CornerProof.Search := (.branch (0,3) .done (.branch (0,1) .done (.branch (1,0) .done .done)))
def cuts : List Cut := [c11505,c11619,c12190,c12418,c12469,c12820,c12825,c12833]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f11505,t11505,c11505.box),(f11619,t11619,c11619.box),(f12190,t12190,c12190.box),(f12418,t12418,c12418.box),(f12469,t12469,c12469.box),(f12820,t12820,c12820.box),(f12825,t12825,c12825.box),(f12833,t12833,c12833.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check11505 : FifthStrict.CornerKernel.rawCheck f11505 t11505 c11505.box = true := check_of_batch batchCheckOK 0 rfl
theorem area11505 : StrictCut c11505 := physical c11505 f11505 t11505 check11505
theorem check11619 : FifthStrict.CornerKernel.rawCheck f11619 t11619 c11619.box = true := check_of_batch batchCheckOK 1 rfl
theorem area11619 : StrictCut c11619 := physical c11619 f11619 t11619 check11619
theorem check12190 : FifthStrict.CornerKernel.rawCheck f12190 t12190 c12190.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12190 : StrictCut c12190 := physical c12190 f12190 t12190 check12190
theorem check12418 : FifthStrict.CornerKernel.rawCheck f12418 t12418 c12418.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12418 : StrictCut c12418 := physical c12418 f12418 t12418 check12418
theorem check12469 : FifthStrict.CornerKernel.rawCheck f12469 t12469 c12469.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12469 : StrictCut c12469 := physical c12469 f12469 t12469 check12469
theorem check12820 : FifthStrict.CornerKernel.rawCheck f12820 t12820 c12820.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12820 : StrictCut c12820 := physical c12820 f12820 t12820 check12820
theorem check12825 : FifthStrict.CornerKernel.rawCheck f12825 t12825 c12825.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12825 : StrictCut c12825 := physical c12825 f12825 t12825 check12825
theorem check12833 : FifthStrict.CornerKernel.rawCheck f12833 t12833 c12833.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12833 : StrictCut c12833 := physical c12833 f12833 t12833 check12833
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11505
  · exact area11619
  · exact area12190
  · exact area12418
  · exact area12469
  · exact area12820
  · exact area12825
  · exact area12833
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0609
