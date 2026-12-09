import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0126
def c28961 : Cut := ⟨28961,[(70742377520284405,75458536021636699),(31834069884127981,33602629322135091),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-7534522176590841),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f28961 : AnnotatedLeaf := [⟨⟨976115083152675,[0, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨15570709899334486,[0, 2, 10, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41665682816853945,[4, 9, 5, 6, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13845086238586828,[0, 5, 6, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t28961 : CornerProof.Search := (.branch (0,0) .done .done)
def c28976 : Cut := ⟨28976,[(58951981266903670,60131020892241743),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(15638256561884849,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-9687242798473938,-8610882487532389),(1359848396685639,4079545190056917),(-3229080932824647,-1076360310941549)]⟩
def f28976 : AnnotatedLeaf := [⟨⟨18605159739840580,[0, 9, 5, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨12590052926275149,[0, 9, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨30442245035776551,[0, 2, 5, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨10420136336035653,[0, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩]
def t28976 : CornerProof.Search := (.branch (0,3) .done .done)
def c29023 : Cut := ⟨29023,[(66026219018932111,70742377520284405),(83122293586334172,84890853024341283),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f29023 : AnnotatedLeaf := [⟨⟨21078839708354140,[0, 9, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨982740201480970,[0, 5, 10, 11, 3, 7, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15178679318813361,[0, 2, 10, 1, 7, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨34817334809279462,[0, 9, 5, 10, 1, 3, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t29023 : CornerProof.Search := (.branch (2,1) .done .done)
def c29156 : Cut := ⟨29156,[(63668139768255964,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-13598483966856393),(-15892118618200210,-12970326574574367),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]⟩
def f29156 : AnnotatedLeaf := [⟨⟨12007938174855540,[8, 10, 1, 6, 4, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7066774067894091,[8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨42706394362527486,[8, 5, 10, 1, 11, 6, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10276487432650817,[4, 7, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t29156 : CornerProof.Search := (.branch (1,0) .done .done)
def c29228 : Cut := ⟨29228,[(0,2358079250676146),(125567720098504814,127336279536511924),(3537118876014220,14148475504056880),(-679924198342820,0),(8610882487532388,9687242798473936),(2719696793371278,4079545190056917),(10763603109415485,11839963420357033),(-2719696793371279,0),(442234027857392,4305441243766194)]⟩
def f29228 : AnnotatedLeaf := [⟨⟨20240220191422272,[0, 9, 2, 3, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28636504715558575,[0, 8, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3197526552107466,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨19983342578839621,[0, 9, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t29228 : CornerProof.Search := (.branch (1,0) .done .done)
def c29405 : Cut := ⟨29405,[(56593902016227524,66026219018932111),(210458573122846097,212227132560853208),(7074237752028440,8842797190035550),(13598483966856391,19037877553598947),(-7494248466707102,-4305441243766195),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f29405 : AnnotatedLeaf := [⟨⟨14243881556613672,[0, 9, 2, 10, 3, 4]⟩,.terminal⟩,⟨⟨836160355605221,[0, 9, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨9127739927108471,[0, 9, 2, 1, 11, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨47849812198600570,[0, 9, 7, 8, 1, 11, 6]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t29405 : CornerProof.Search := (.branch (2,3) .done .done)
def c29448 : Cut := ⟨29448,[(4716158501352293,9432317002704587),(113187804032455044,134410517288540364),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(12916323731298582,13992684042240130),(0,5439393586742556),(10763603109415485,12916323731298582),(0,1359848396685639),(0,4305441243766194)]⟩
def f29448 : AnnotatedLeaf := [⟨⟨12893889621095079,[0, 9, 10, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10162753898111926,[4, 0, 9, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7773091979914178,[0, 5, 1, 11, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨41227858538806750,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t29448 : CornerProof.Search := (.branch (1,3) .done .done)
def c29491 : Cut := ⟨29491,[(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-10878787173485114,-2719696793371279),(-8610882487532389,-1072163676664779),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f29491 : AnnotatedLeaf := [⟨⟨23758613468931722,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23419204258332757,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24500850066936227,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨378926243727228,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t29491 : CornerProof.Search := (.branch (2,0) .done .done)
def cuts : List Cut := [c28961,c28976,c29023,c29156,c29228,c29405,c29448,c29491]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f28961,t28961,c28961.box),(f28976,t28976,c28976.box),(f29023,t29023,c29023.box),(f29156,t29156,c29156.box),(f29228,t29228,c29228.box),(f29405,t29405,c29405.box),(f29448,t29448,c29448.box),(f29491,t29491,c29491.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check28961 : FifthStrict.CornerKernel.rawCheck f28961 t28961 c28961.box = true := check_of_batch batchCheckOK 0 rfl
theorem area28961 : StrictCut c28961 := physical c28961 f28961 t28961 check28961
theorem check28976 : FifthStrict.CornerKernel.rawCheck f28976 t28976 c28976.box = true := check_of_batch batchCheckOK 1 rfl
theorem area28976 : StrictCut c28976 := physical c28976 f28976 t28976 check28976
theorem check29023 : FifthStrict.CornerKernel.rawCheck f29023 t29023 c29023.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29023 : StrictCut c29023 := physical c29023 f29023 t29023 check29023
theorem check29156 : FifthStrict.CornerKernel.rawCheck f29156 t29156 c29156.box = true := check_of_batch batchCheckOK 3 rfl
theorem area29156 : StrictCut c29156 := physical c29156 f29156 t29156 check29156
theorem check29228 : FifthStrict.CornerKernel.rawCheck f29228 t29228 c29228.box = true := check_of_batch batchCheckOK 4 rfl
theorem area29228 : StrictCut c29228 := physical c29228 f29228 t29228 check29228
theorem check29405 : FifthStrict.CornerKernel.rawCheck f29405 t29405 c29405.box = true := check_of_batch batchCheckOK 5 rfl
theorem area29405 : StrictCut c29405 := physical c29405 f29405 t29405 check29405
theorem check29448 : FifthStrict.CornerKernel.rawCheck f29448 t29448 c29448.box = true := check_of_batch batchCheckOK 6 rfl
theorem area29448 : StrictCut c29448 := physical c29448 f29448 t29448 check29448
theorem check29491 : FifthStrict.CornerKernel.rawCheck f29491 t29491 c29491.box = true := check_of_batch batchCheckOK 7 rfl
theorem area29491 : StrictCut c29491 := physical c29491 f29491 t29491 check29491
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area28961
  · exact area28976
  · exact area29023
  · exact area29156
  · exact area29228
  · exact area29405
  · exact area29448
  · exact area29491
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0126
