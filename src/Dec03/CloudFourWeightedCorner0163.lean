import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0163
def c19829 : Cut := ⟨19829,[(71921417145622478,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-1359848396685640,0),(-10763603109415486,-10225422953944712),(-5439393586742557,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19829 : AnnotatedLeaf := [⟨⟨8764178966010180,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨12545390548626531,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18091972040285921,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21473587370473814,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11182465112531487,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19829 : CornerProof.Search := (.branch (2,1) .done .done)
def c19963 : Cut := ⟨19963,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19963 : AnnotatedLeaf := [⟨⟨3037065891457641,[0, 5, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11705749738335523,[0, 9, 5, 10, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25087304462455921,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32113182170796193,[0, 2, 10, 11, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨114291774882656,[0, 9, 2, 10, 1, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩]
def t19963 : CornerProof.Search := (.branch (0,1) .done .done)
def c20118 : Cut := ⟨20118,[(2358079250676146,4716158501352293),(123799160660497704,125567720098504814),(7074237752028440,10611356628042660),(-19037877553598949,-18357953355256130),(8610882487532388,9687242798473936),(-12238635570170754,-10878787173485114),(10763603109415485,11839963420357033),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f20118 : AnnotatedLeaf := [⟨⟨15575020456667429,[4, 7, 12, 0, 2, 1, 11, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨2548700880127543,[4, 7, 0, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31178352414089954,[2, 10, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨13805650126176186,[2, 5, 10, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8949870160866822,[4, 7, 12, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t20118 : CornerProof.Search := (.branch (1,1) .done .done)
def c20338 : Cut := ⟨20338,[(58951981266903670,60131020892241743),(330720614907329582,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-10878787173485114,-5439393586742557),(-4305441243766195,-3229080932824647),(-2719696793371279,-2039772595028460),(-1076360310941549,0)]⟩
def f20338 : AnnotatedLeaf := [⟨⟨1752567221890105,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6886177135649326,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨18115713018024498,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12097316192812087,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33205820469551918,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20338 : CornerProof.Search := (.branch (0,1) .done .done)
def c20363 : Cut := ⟨20363,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-679924198342820,0),(-4305441243766195,-3229080932824647),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f20363 : AnnotatedLeaf := [⟨⟨27821525788763762,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11757063620131658,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5047808846782232,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8473160257672737,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18958035524577544,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20363 : CornerProof.Search := (.branch (0,3) .done .done)
def c20430 : Cut := ⟨20430,[(58951981266903670,61310060517579817),(328952055469322472,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-5381801554707744),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f20430 : AnnotatedLeaf := [⟨⟨23599493007314288,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11875675031722718,[2, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨845834737805154,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21334093977813645,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14402497283272129,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t20430 : CornerProof.Search := (.branch (1,3) .done .done)
def c20487 : Cut := ⟨20487,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(0,679924198342819),(-4843621399236970,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20487 : AnnotatedLeaf := [⟨⟨20525981678755444,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15948761235324740,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16708862784406558,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7660023742865218,[0, 9, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11213964596575974,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t20487 : CornerProof.Search := (.branch (2,0) .done .done)
def c20590 : Cut := ⟨20590,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-20397725950284588,-19037877553598949),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-1076360310941549)]⟩
def f20590 : AnnotatedLeaf := [⟨⟨262578233224757,[2, 7, 10, 1, 4, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18158418959980098,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20726690829331803,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5698149170039173,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨27211756845352102,[4, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20590 : CornerProof.Search := (.branch (1,3) .done .done)
def cuts : List Cut := [c19829,c19963,c20118,c20338,c20363,c20430,c20487,c20590]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19829,t19829,c19829.box),(f19963,t19963,c19963.box),(f20118,t20118,c20118.box),(f20338,t20338,c20338.box),(f20363,t20363,c20363.box),(f20430,t20430,c20430.box),(f20487,t20487,c20487.box),(f20590,t20590,c20590.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19829 : FifthStrict.CornerKernel.rawCheck f19829 t19829 c19829.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19829 : StrictCut c19829 := physical c19829 f19829 t19829 check19829
theorem check19963 : FifthStrict.CornerKernel.rawCheck f19963 t19963 c19963.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19963 : StrictCut c19963 := physical c19963 f19963 t19963 check19963
theorem check20118 : FifthStrict.CornerKernel.rawCheck f20118 t20118 c20118.box = true := check_of_batch batchCheckOK 2 rfl
theorem area20118 : StrictCut c20118 := physical c20118 f20118 t20118 check20118
theorem check20338 : FifthStrict.CornerKernel.rawCheck f20338 t20338 c20338.box = true := check_of_batch batchCheckOK 3 rfl
theorem area20338 : StrictCut c20338 := physical c20338 f20338 t20338 check20338
theorem check20363 : FifthStrict.CornerKernel.rawCheck f20363 t20363 c20363.box = true := check_of_batch batchCheckOK 4 rfl
theorem area20363 : StrictCut c20363 := physical c20363 f20363 t20363 check20363
theorem check20430 : FifthStrict.CornerKernel.rawCheck f20430 t20430 c20430.box = true := check_of_batch batchCheckOK 5 rfl
theorem area20430 : StrictCut c20430 := physical c20430 f20430 t20430 check20430
theorem check20487 : FifthStrict.CornerKernel.rawCheck f20487 t20487 c20487.box = true := check_of_batch batchCheckOK 6 rfl
theorem area20487 : StrictCut c20487 := physical c20487 f20487 t20487 check20487
theorem check20590 : FifthStrict.CornerKernel.rawCheck f20590 t20590 c20590.box = true := check_of_batch batchCheckOK 7 rfl
theorem area20590 : StrictCut c20590 := physical c20590 f20590 t20590 check20590
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19829
  · exact area19963
  · exact area20118
  · exact area20338
  · exact area20363
  · exact area20430
  · exact area20487
  · exact area20590
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0163
