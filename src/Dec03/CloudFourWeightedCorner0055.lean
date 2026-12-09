import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0055
def c18635 : Cut := ⟨18635,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18635 : AnnotatedLeaf := [⟨⟨769025448997749,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨24616990166662700,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46671578422267486,[0, 7, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t18635 : CornerProof.Search := (.branch (2,1) .done .done)
def c18636 : Cut := ⟨18636,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(219301370312881648,226375608064910089),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f18636 : AnnotatedLeaf := [⟨⟨769025448997749,[0, 2, 1, 5, 10]⟩,.terminal⟩,⟨⟨24616990166662700,[0, 2, 12, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨46671578422267486,[0, 7, 1, 3, 5, 10]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t18636 : CornerProof.Search := (.branch (2,1) .done .done)
def c18907 : Cut := ⟨18907,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,3537118876014220),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-10763603109415486,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f18907 : AnnotatedLeaf := [⟨⟨9406151898145654,[2, 7, 10, 11, 1, 8, 4, 12, 0]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 11 true) .terminal .terminal) .terminal)⟩,⟨⟨12512672450278312,[0, 6, 2, 7, 10, 1, 3, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨50138769689503968,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t18907 : CornerProof.Search := (.branch (2,3) .done .done)
def c18950 : Cut := ⟨18950,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f18950 : AnnotatedLeaf := [⟨⟨43716273544576108,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1228356293962144,[0, 8, 2, 10, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨27112964199389683,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩]
def t18950 : CornerProof.Search := (.branch (2,0) .done .done)
def c19072 : Cut := ⟨19072,[(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f19072 : AnnotatedLeaf := [⟨⟨1696617740958818,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨33256763137718279,[4, 7, 0, 2, 8, 5, 10, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨37104213159250837,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t19072 : CornerProof.Search := (.branch (2,3) .done .done)
def c19075 : Cut := ⟨19075,[(0,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(8610882487532388,9687242798473936),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19075 : AnnotatedLeaf := [⟨⟨38549356526315939,[0, 9, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17257895013003363,[0, 9, 2, 8, 3, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 4 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16250342498608632,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t19075 : CornerProof.Search := (.branch (2,3) .done .done)
def c19079 : Cut := ⟨19079,[(0,2358079250676146),(122030601222490594,123799160660497704),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(6458161865649291,7534522176590839),(-4079545190056918,0),(8610882487532388,9687242798473936),(-2719696793371279,0),(1076360310941548,3229080932824645)]⟩
def f19079 : AnnotatedLeaf := [⟨⟨27110782007211838,[0, 9, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨16499087619070569,[0, 2, 8, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨28447724411645528,[0, 9, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩]
def t19079 : CornerProof.Search := (.branch (1,0) .done .done)
def c19143 : Cut := ⟨19143,[(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(2719696793371278,5439393586742556),(6458161865649291,7534522176590839),(-2719696793371279,-1359848396685640),(5381801554707742,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f19143 : AnnotatedLeaf := [⟨⟨4384940153482824,[4, 0, 9, 8, 10, 1]⟩,.terminal⟩,⟨⟨21875195254755028,[0, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45797458629690082,[0, 9, 8, 2, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t19143 : CornerProof.Search := (.branch (0,0) .done .done)
def cuts : List Cut := [c18635,c18636,c18907,c18950,c19072,c19075,c19079,c19143]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f18635,t18635,c18635.box),(f18636,t18636,c18636.box),(f18907,t18907,c18907.box),(f18950,t18950,c18950.box),(f19072,t19072,c19072.box),(f19075,t19075,c19075.box),(f19079,t19079,c19079.box),(f19143,t19143,c19143.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check18635 : FifthStrict.CornerKernel.rawCheck f18635 t18635 c18635.box = true := check_of_batch batchCheckOK 0 rfl
theorem area18635 : StrictCut c18635 := physical c18635 f18635 t18635 check18635
theorem check18636 : FifthStrict.CornerKernel.rawCheck f18636 t18636 c18636.box = true := check_of_batch batchCheckOK 1 rfl
theorem area18636 : StrictCut c18636 := physical c18636 f18636 t18636 check18636
theorem check18907 : FifthStrict.CornerKernel.rawCheck f18907 t18907 c18907.box = true := check_of_batch batchCheckOK 2 rfl
theorem area18907 : StrictCut c18907 := physical c18907 f18907 t18907 check18907
theorem check18950 : FifthStrict.CornerKernel.rawCheck f18950 t18950 c18950.box = true := check_of_batch batchCheckOK 3 rfl
theorem area18950 : StrictCut c18950 := physical c18950 f18950 t18950 check18950
theorem check19072 : FifthStrict.CornerKernel.rawCheck f19072 t19072 c19072.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19072 : StrictCut c19072 := physical c19072 f19072 t19072 check19072
theorem check19075 : FifthStrict.CornerKernel.rawCheck f19075 t19075 c19075.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19075 : StrictCut c19075 := physical c19075 f19075 t19075 check19075
theorem check19079 : FifthStrict.CornerKernel.rawCheck f19079 t19079 c19079.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19079 : StrictCut c19079 := physical c19079 f19079 t19079 check19079
theorem check19143 : FifthStrict.CornerKernel.rawCheck f19143 t19143 c19143.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19143 : StrictCut c19143 := physical c19143 f19143 t19143 check19143
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area18635
  · exact area18636
  · exact area18907
  · exact area18950
  · exact area19072
  · exact area19075
  · exact area19079
  · exact area19143
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0055
