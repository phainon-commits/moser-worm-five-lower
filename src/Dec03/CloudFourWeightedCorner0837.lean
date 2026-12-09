import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0837
def c12118 : Cut := ⟨12118,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f12118 : AnnotatedLeaf := [⟨⟨29501150303614278,[2, 10, 1, 3, 5, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨16742471726593677,[0, 9, 6, 2, 7, 10, 11, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6097292606848547,[0, 6, 2, 7, 10, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19716679400871431,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12118 : CornerProof.Search := (.branch (2,0) (.branch (1,0) .done (.branch (1,3) .done (.branch (0,0) (.branch (0,3) .done .done) .done))) .done)
def c12294 : Cut := ⟨12294,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f12294 : AnnotatedLeaf := [⟨⟨30728655453275647,[2, 7, 10, 1, 11, 8, 5, 4, 0, 6]⟩,(.rotate 9 .terminal)⟩,⟨⟨13434720690499025,[0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14129136769881181,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13765081124272080,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t12294 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,0) .done (.branch (1,3) (.branch (1,0) .done .done) .done))) .done)
def c12379 : Cut := ⟨12379,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-8159090380113836),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f12379 : AnnotatedLeaf := [⟨⟨3503800870382216,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4401414609150122,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20242450806303310,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨43909927752092287,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t12379 : CornerProof.Search := (.branch (2,1) .done (.branch (1,0) .done (.branch (1,3) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)))
def c12711 : Cut := ⟨12711,[(61310060517579817,66026219018932111),(311266461089251372,318340698841279812),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(8159090380113834,10878787173485113),(-12871257470835382,-8610882487532389),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12711 : AnnotatedLeaf := [⟨⟨22003891054455490,[0, 9, 6, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨25076461091589905,[0, 2, 10, 1, 11, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17350346275248312,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7626895616634227,[0, 9, 6, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12711 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,3) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done) .done)
def c12763 : Cut := ⟨12763,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f12763 : AnnotatedLeaf := [⟨⟨20177007162649341,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8800367226484750,[0, 9, 6, 2, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41575980623879138,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1504239024914705,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t12763 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,1) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)))
def c13049 : Cut := ⟨13049,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(0,7074237752028440),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-11301783264886261,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f13049 : AnnotatedLeaf := [⟨⟨26023940729068632,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18002369016562879,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19655946974429203,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8375337317867221,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t13049 : CornerProof.Search := (.branch (2,3) (.branch (1,1) .done .done) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)))
def c13092 : Cut := ⟨13092,[(16506554754733027,18864634005409174),(7074237752028440,14148475504056880),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f13092 : AnnotatedLeaf := [⟨⟨7319596559995067,[4, 0, 9, 6, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨19956893026357572,[4, 0, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨13909886249900963,[8, 0, 2, 6, 1, 11, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨30871218201674332,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t13092 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done (.branch (1,1) .done (.branch (1,0) (.branch (0,0) .done .done) .done))) .done)
def c13128 : Cut := ⟨13128,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(0,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-8610882487532389,-6458161865649292),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f13128 : AnnotatedLeaf := [⟨⟨13347753155275551,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13460263810548778,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨29876939807836515,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨15372637264267089,[0, 6, 2, 7, 10, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t13128 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (0,0) (.branch (1,0) (.branch (1,3) .done .done) .done) .done) .done))
def cuts : List Cut := [c12118,c12294,c12379,c12711,c12763,c13049,c13092,c13128]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12118,t12118,c12118.box),(f12294,t12294,c12294.box),(f12379,t12379,c12379.box),(f12711,t12711,c12711.box),(f12763,t12763,c12763.box),(f13049,t13049,c13049.box),(f13092,t13092,c13092.box),(f13128,t13128,c13128.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12118 : FifthStrict.CornerKernel.rawCheck f12118 t12118 c12118.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12118 : StrictCut c12118 := physical c12118 f12118 t12118 check12118
theorem check12294 : FifthStrict.CornerKernel.rawCheck f12294 t12294 c12294.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12294 : StrictCut c12294 := physical c12294 f12294 t12294 check12294
theorem check12379 : FifthStrict.CornerKernel.rawCheck f12379 t12379 c12379.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12379 : StrictCut c12379 := physical c12379 f12379 t12379 check12379
theorem check12711 : FifthStrict.CornerKernel.rawCheck f12711 t12711 c12711.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12711 : StrictCut c12711 := physical c12711 f12711 t12711 check12711
theorem check12763 : FifthStrict.CornerKernel.rawCheck f12763 t12763 c12763.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12763 : StrictCut c12763 := physical c12763 f12763 t12763 check12763
theorem check13049 : FifthStrict.CornerKernel.rawCheck f13049 t13049 c13049.box = true := check_of_batch batchCheckOK 5 rfl
theorem area13049 : StrictCut c13049 := physical c13049 f13049 t13049 check13049
theorem check13092 : FifthStrict.CornerKernel.rawCheck f13092 t13092 c13092.box = true := check_of_batch batchCheckOK 6 rfl
theorem area13092 : StrictCut c13092 := physical c13092 f13092 t13092 check13092
theorem check13128 : FifthStrict.CornerKernel.rawCheck f13128 t13128 c13128.box = true := check_of_batch batchCheckOK 7 rfl
theorem area13128 : StrictCut c13128 := physical c13128 f13128 t13128 check13128
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12118
  · exact area12294
  · exact area12379
  · exact area12711
  · exact area12763
  · exact area13049
  · exact area13092
  · exact area13128
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0837
