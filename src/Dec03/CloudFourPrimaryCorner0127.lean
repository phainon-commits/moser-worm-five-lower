import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0127
def c1232 : Cut := ⟨1232,[(61310060517579817,63668139768255964),(338679132378361577,339563412097365133),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-5650891632443131,-5381801554707744),(0,679924198342819),(-6458161865649292,-5919981710178518),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1232 : AnnotatedLeaf := [⟨⟨6062720474319104,[5, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨23943695306062592,[6, 2, 7, 10, 1, 8, 4, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6452191570352128,[7, 1, 11, 5, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10364072279198976,[5, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨7767276544792576,[7, 1, 11, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3013045398438656,[7, 1, 3, 5, 0, 6, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13313048130401024,[7, 1, 11, 3, 5, 12, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 0 true) .terminal .terminal))⟩,⟨⟨1141544334362880,[4, 0, 9, 6, 2, 7, 10, 1]⟩,.terminal⟩]
def t1232 : CornerProof.Search := (.branch (0,3) (.branch (0,0) .done (.branch (2,3) .done .done)) .done)
def c368 : Cut := ⟨368,[(61858469574247367,61887292611862537),(85701187335835951,85730010373451121),(5012953159537366,5041776197152536),(14958332363542030,16313646448840841),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f368 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t368 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) .done (.branch (2,1) .done .done)))
def c14954 : Cut := ⟨14954,[(61887292611862537,63668139768255964),(85775132743344838,86659412462348393),(4421398595017775,5305678314021330),(15978218661056259,16318180760227669),(-6727251943384680,-6458161865649292),(4759469388399736,5099431487571146),(-9687242798473938,-9149062643003164),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f14954 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t14954 : CornerProof.Search := (.branch (0,0) .done (.branch (2,1) (.branch (1,3) .done .done) .done))
def c22451 : Cut := ⟨22451,[(61310060517579817,62489100142917890),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(16318180760227669,16658142859399078),(-6727251943384680,-6458161865649292),(8159090380113834,8499052479285243),(-11032693187150874,-10763603109415486),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def f22451 : AnnotatedLeaf := [⟨⟨27520465548860160,[12, 0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6184866708315904,[4, 12, 0, 9, 2, 10, 3]⟩,.terminal⟩,⟨⟨8953226690597632,[3, 5, 12, 0, 9, 7]⟩,.terminal⟩,⟨⟨16018878972470016,[12, 0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨814675701471488,[12, 0, 9, 6, 2, 7, 3, 5]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5821757912609024,[12, 0, 9, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨946913845008128,[4, 12, 0, 6, 2, 10, 3]⟩,.terminal⟩,⟨⟨4104805918877184,[0, 2, 3, 4, 12]⟩,.terminal⟩,⟨⟨1692002739718400,[12, 0, 6, 2, 10, 3, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩]
def t22451 : CornerProof.Search := (.branch (0,0) (.branch (1,3) (.branch (2,3) .done .done) .done) .done)
def c240 : Cut := ⟨240,[(58362461454234633,58951981266903670),(35371188760142201,42445426512170641),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-13992684042240132,-12916323731298583),(-19037877553598949,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f240 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 8, 5, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t240 : CornerProof.Search := (.branch (1,0) .done (.branch (2,0) (.branch (0,0) (.branch (1,1) .done .done) .done) .done))
def c271 : Cut := ⟨271,[(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-11125802046999011,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f271 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 5, 2, 1, 7, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t271 : CornerProof.Search := (.branch (1,1) (.branch (2,0) .done (.branch (0,0) (.branch (1,0) .done .done) .done)) .done)
def c285 : Cut := ⟨285,[(61310060517579817,63668139768255964),(91965090776369723,99039328528398163),(0,7074237752028440),(-2719696793371279,0),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,-949644149522090),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f285 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t285 : CornerProof.Search := (.branch (1,0) (.branch (2,0) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done)
def c289 : Cut := ⟨289,[(57772941641565597,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8072702332061615,-7534522176590841),(-21345284572891236,-16318180760227671),(-11470862085840616,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2989866293865354)]⟩
def f289 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 5, 2, 6, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 5 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t289 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (2,3) .done .done))) .done)
def cuts : List Cut := [c1232,c368,c14954,c22451,c240,c271,c285,c289]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f1232,t1232,c1232.box),(f368,t368,c368.box),(f14954,t14954,c14954.box),(f22451,t22451,c22451.box),(f240,t240,c240.box),(f271,t271,c271.box),(f285,t285,c285.box),(f289,t289,c289.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check1232 : FifthStrict.CornerKernel.rawCheck f1232 t1232 c1232.box = true := check_of_batch batchCheckOK 0 rfl
theorem area1232 : StrictCut c1232 := physical c1232 f1232 t1232 check1232
theorem check368 : FifthStrict.CornerKernel.rawCheck f368 t368 c368.box = true := check_of_batch batchCheckOK 1 rfl
theorem area368 : StrictCut c368 := physical c368 f368 t368 check368
theorem check14954 : FifthStrict.CornerKernel.rawCheck f14954 t14954 c14954.box = true := check_of_batch batchCheckOK 2 rfl
theorem area14954 : StrictCut c14954 := physical c14954 f14954 t14954 check14954
theorem check22451 : FifthStrict.CornerKernel.rawCheck f22451 t22451 c22451.box = true := check_of_batch batchCheckOK 3 rfl
theorem area22451 : StrictCut c22451 := physical c22451 f22451 t22451 check22451
theorem check240 : FifthStrict.CornerKernel.rawCheck f240 t240 c240.box = true := check_of_batch batchCheckOK 4 rfl
theorem area240 : StrictCut c240 := physical c240 f240 t240 check240
theorem check271 : FifthStrict.CornerKernel.rawCheck f271 t271 c271.box = true := check_of_batch batchCheckOK 5 rfl
theorem area271 : StrictCut c271 := physical c271 f271 t271 check271
theorem check285 : FifthStrict.CornerKernel.rawCheck f285 t285 c285.box = true := check_of_batch batchCheckOK 6 rfl
theorem area285 : StrictCut c285 := physical c285 f285 t285 check285
theorem check289 : FifthStrict.CornerKernel.rawCheck f289 t289 c289.box = true := check_of_batch batchCheckOK 7 rfl
theorem area289 : StrictCut c289 := physical c289 f289 t289 check289
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area1232
  · exact area368
  · exact area14954
  · exact area22451
  · exact area240
  · exact area271
  · exact area285
  · exact area289
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0127
