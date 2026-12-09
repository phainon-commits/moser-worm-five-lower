import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0811
def c9479 : Cut := ⟨9479,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f9479 : AnnotatedLeaf := [⟨⟨21630411068179763,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21135027719247965,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨29292155250500207,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t9479 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done))) .done)
def c9497 : Cut := ⟨9497,[(0,4716158501352293),(125567720098504814,127336279536511924),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f9497 : AnnotatedLeaf := [⟨⟨17535671435062912,[7, 0, 8, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨19160534441676407,[9, 2, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨35361388161188615,[9, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 7 true) .terminal .terminal))⟩]
def t9497 : CornerProof.Search := (.branch (1,1) .done (.branch (2,1) (.branch (0,1) (.branch (1,0) .done (.branch (2,0) .done .done)) .done) .done))
def c9660 : Cut := ⟨9660,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9660 : AnnotatedLeaf := [⟨⟨15228714542024908,[0, 9, 6, 2, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21124015877727089,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35704863618175937,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩]
def t9660 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (0,0) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)) .done)
def c10130 : Cut := ⟨10130,[(14148475504056880,16506554754733027),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(0,5439393586742556),(2152720621883097,3229080932824645),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f10130 : AnnotatedLeaf := [⟨⟨37337003359298490,[0, 8, 3, 1, 4, 7]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26520316285046391,[2, 1, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨8200274393583054,[0, 2, 1, 11, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t10130 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (2,1) (.branch (0,3) .done (.branch (2,0) .done .done)) .done)) .done)
def c10171 : Cut := ⟨10171,[(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,3537118876014220),(-2719696793371279,0),(-2152720621883098,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(0,2152720621883097)]⟩
def f10171 : AnnotatedLeaf := [⟨⟨26768390981653399,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15118636046723244,[0, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30170567009551292,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10171 : CornerProof.Search := (.branch (1,1) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (2,1) .done .done)) .done)) .done)
def c10270 : Cut := ⟨10270,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-12679778826198396,-8610882487532389),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f10270 : AnnotatedLeaf := [⟨⟨23366235250630789,[0, 9, 2, 8, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨16109250542838981,[0, 2, 8, 11, 5, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨32582108244458164,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t10270 : CornerProof.Search := (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done))
def c10517 : Cut := ⟨10517,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-11558711371827934,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f10517 : AnnotatedLeaf := [⟨⟨14056437358853158,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨11940148552112479,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨46061008126962298,[0, 9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t10517 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done (.branch (0,3) (.branch (0,1) .done (.branch (2,1) .done .done)) .done)))
def c10627 : Cut := ⟨10627,[(0,9432317002704587),(127336279536511924,134410517288540364),(0,7074237752028440),(0,2719696793371278),(8610882487532388,10603014834766619),(-5439393586742557,-2719696793371279),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]⟩
def f10627 : AnnotatedLeaf := [⟨⟨23402707753025187,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25391829680084823,[0, 8, 1, 11, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23263056604817924,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t10627 : CornerProof.Search := (.branch (2,3) .done (.branch (1,3) (.branch (0,1) (.branch (0,0) (.branch (1,0) .done .done) .done) .done) .done))
def cuts : List Cut := [c9479,c9497,c9660,c10130,c10171,c10270,c10517,c10627]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9479,t9479,c9479.box),(f9497,t9497,c9497.box),(f9660,t9660,c9660.box),(f10130,t10130,c10130.box),(f10171,t10171,c10171.box),(f10270,t10270,c10270.box),(f10517,t10517,c10517.box),(f10627,t10627,c10627.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9479 : FifthStrict.CornerKernel.rawCheck f9479 t9479 c9479.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9479 : StrictCut c9479 := physical c9479 f9479 t9479 check9479
theorem check9497 : FifthStrict.CornerKernel.rawCheck f9497 t9497 c9497.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9497 : StrictCut c9497 := physical c9497 f9497 t9497 check9497
theorem check9660 : FifthStrict.CornerKernel.rawCheck f9660 t9660 c9660.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9660 : StrictCut c9660 := physical c9660 f9660 t9660 check9660
theorem check10130 : FifthStrict.CornerKernel.rawCheck f10130 t10130 c10130.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10130 : StrictCut c10130 := physical c10130 f10130 t10130 check10130
theorem check10171 : FifthStrict.CornerKernel.rawCheck f10171 t10171 c10171.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10171 : StrictCut c10171 := physical c10171 f10171 t10171 check10171
theorem check10270 : FifthStrict.CornerKernel.rawCheck f10270 t10270 c10270.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10270 : StrictCut c10270 := physical c10270 f10270 t10270 check10270
theorem check10517 : FifthStrict.CornerKernel.rawCheck f10517 t10517 c10517.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10517 : StrictCut c10517 := physical c10517 f10517 t10517 check10517
theorem check10627 : FifthStrict.CornerKernel.rawCheck f10627 t10627 c10627.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10627 : StrictCut c10627 := physical c10627 f10627 t10627 check10627
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9479
  · exact area9497
  · exact area9660
  · exact area10130
  · exact area10171
  · exact area10270
  · exact area10517
  · exact area10627
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0811
