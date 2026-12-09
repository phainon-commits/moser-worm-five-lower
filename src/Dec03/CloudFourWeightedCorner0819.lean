import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0819
def c21499 : Cut := ⟨21499,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-4305441243766195,-3229080932824647),(-8159090380113836,-2719696793371279),(-6458161865649292,-2152720621883098),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f21499 : AnnotatedLeaf := [⟨⟨18819369456919989,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26516129594717599,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨26722094986290346,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t21499 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done (.branch (0,0) .done (.branch (1,0) .done (.branch (1,3) .done .done)))))
def c21694 : Cut := ⟨21694,[(63668139768255964,66026219018932111),(311266461089251372,318340698841279812),(3537118876014220,5305678314021330),(17678029156913308,18357953355256127),(-6458161865649292,-5919981710178518),(8159090380113834,10878787173485113),(-12147082253633908,-9020769861426154),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f21694 : AnnotatedLeaf := [⟨⟨38201834639774029,[0, 2, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3992381478033675,[0, 9, 7, 10, 3, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29863377920120231,[0, 9, 6, 7, 3, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t21694 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (1,1) .done (.branch (2,1) (.branch (1,3) .done .done) .done)) .done))
def c24267 : Cut := ⟨24267,[(70742377520284405,73100456770960552),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f24267 : AnnotatedLeaf := [⟨⟨7548378131348392,[0, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨4360944614380224,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨60148271292199318,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t24267 : CornerProof.Search := (.branch (2,0) (.branch (0,0) .done (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)) .done)
def c25961 : Cut := ⟨25961,[(0,9432317002704587),(435065621749749076,438602740625763297),(0,7074237752028440),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]⟩
def f25961 : AnnotatedLeaf := [⟨⟨44182052247170205,[8, 0, 2, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6822811265833264,[0, 2, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21052730524924465,[4, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t25961 : CornerProof.Search := (.branch (2,0) (.branch (0,3) (.branch (2,3) (.branch (0,0) .done (.branch (0,1) .done .done)) .done) .done) .done)
def c26379 : Cut := ⟨26379,[(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,10611356628042660),(-2719696793371279,0),(10225422953944710,10763603109415485),(0,2719696793371278),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f26379 : AnnotatedLeaf := [⟨⟨24891150097490558,[4, 7, 0, 2, 1, 11, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨27443910056500612,[2, 1, 11, 6, 4, 7, 12, 0]⟩,.terminal⟩,⟨⟨19722533883936764,[9, 10, 1, 6, 4, 7, 12]⟩,(.rotate 3 .terminal)⟩]
def t26379 : CornerProof.Search := (.branch (1,1) (.branch (0,1) .done (.branch (0,3) (.branch (2,3) (.branch (1,3) .done .done) .done) .done)) .done)
def c26401 : Cut := ⟨26401,[(9432317002704587,14148475504056880),(113187804032455044,141484755040568805),(14148475504056880,21222713256085320),(-12238635570170754,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-5439393586742557),(4305441243766194,12916323731298582),(-10878787173485114,-8159090380113836),(0,2152720621883097)]⟩
def f26401 : AnnotatedLeaf := [⟨⟨18269159358182176,[9, 2, 1, 11, 4, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨5703753299602135,[9, 1, 4, 12]⟩,.terminal⟩,⟨⟨48084681380143623,[9, 2, 1, 4, 12]⟩,.terminal⟩]
def t26401 : CornerProof.Search := (.branch (2,0) .done (.branch (0,3) (.branch (2,1) (.branch (0,0) (.branch (0,1) .done .done) .done) .done) .done))
def c26905 : Cut := ⟨26905,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(4759469388399736,5439393586742556),(-6458161865649292,-4305441243766195),(0,679924198342819),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]⟩
def f26905 : AnnotatedLeaf := [⟨⟨23004421533306804,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22646569974844626,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26406602529776505,[0, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t26905 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,1) .done .done)))))
def c26930 : Cut := ⟨26930,[(63668139768255964,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-5381801554707744),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f26930 : AnnotatedLeaf := [⟨⟨17652630043965241,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨22320027823568617,[0, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32084936170394077,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t26930 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done (.branch (0,1) (.branch (2,3) .done (.branch (2,0) .done .done)) .done)) .done)
def cuts : List Cut := [c21499,c21694,c24267,c25961,c26379,c26401,c26905,c26930]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f21499,t21499,c21499.box),(f21694,t21694,c21694.box),(f24267,t24267,c24267.box),(f25961,t25961,c25961.box),(f26379,t26379,c26379.box),(f26401,t26401,c26401.box),(f26905,t26905,c26905.box),(f26930,t26930,c26930.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check21499 : FifthStrict.CornerKernel.rawCheck f21499 t21499 c21499.box = true := check_of_batch batchCheckOK 0 rfl
theorem area21499 : StrictCut c21499 := physical c21499 f21499 t21499 check21499
theorem check21694 : FifthStrict.CornerKernel.rawCheck f21694 t21694 c21694.box = true := check_of_batch batchCheckOK 1 rfl
theorem area21694 : StrictCut c21694 := physical c21694 f21694 t21694 check21694
theorem check24267 : FifthStrict.CornerKernel.rawCheck f24267 t24267 c24267.box = true := check_of_batch batchCheckOK 2 rfl
theorem area24267 : StrictCut c24267 := physical c24267 f24267 t24267 check24267
theorem check25961 : FifthStrict.CornerKernel.rawCheck f25961 t25961 c25961.box = true := check_of_batch batchCheckOK 3 rfl
theorem area25961 : StrictCut c25961 := physical c25961 f25961 t25961 check25961
theorem check26379 : FifthStrict.CornerKernel.rawCheck f26379 t26379 c26379.box = true := check_of_batch batchCheckOK 4 rfl
theorem area26379 : StrictCut c26379 := physical c26379 f26379 t26379 check26379
theorem check26401 : FifthStrict.CornerKernel.rawCheck f26401 t26401 c26401.box = true := check_of_batch batchCheckOK 5 rfl
theorem area26401 : StrictCut c26401 := physical c26401 f26401 t26401 check26401
theorem check26905 : FifthStrict.CornerKernel.rawCheck f26905 t26905 c26905.box = true := check_of_batch batchCheckOK 6 rfl
theorem area26905 : StrictCut c26905 := physical c26905 f26905 t26905 check26905
theorem check26930 : FifthStrict.CornerKernel.rawCheck f26930 t26930 c26930.box = true := check_of_batch batchCheckOK 7 rfl
theorem area26930 : StrictCut c26930 := physical c26930 f26930 t26930 check26930
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area21499
  · exact area21694
  · exact area24267
  · exact area25961
  · exact area26379
  · exact area26401
  · exact area26905
  · exact area26930
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0819
