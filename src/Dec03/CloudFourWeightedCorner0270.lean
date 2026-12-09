import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0270
def c12100 : Cut := ⟨12100,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f12100 : AnnotatedLeaf := [⟨⟨64607325563453913,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨312525170442351,[0, 9, 2, 1, 3, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7137743304031670,[2, 10, 1, 3, 5, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t12100 : CornerProof.Search := (.branch (0,1) (.branch (2,0) .done .done) .done)
def c12279 : Cut := ⟨12279,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-13598483966856393,-10878787173485114),(-9687242798473938,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f12279 : AnnotatedLeaf := [⟨⟨44571024300447141,[0, 6, 2, 7, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7534479526029648,[0, 6, 2, 7, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨19952090211451145,[0, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t12279 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c12586 : Cut := ⟨12586,[(0,4716158501352293),(113187804032455044,127336279536511924),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(6458161865649291,8610882487532388)]⟩
def f12586 : AnnotatedLeaf := [⟨⟨5843332966536462,[2, 3, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨52522701102949824,[2, 5, 12, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨13691559968441648,[0, 8, 12, 1, 4, 10, 11]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩]
def t12586 : CornerProof.Search := (.branch (0,0) .done (.branch (1,0) .done .done))
def c12605 : Cut := ⟨12605,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,-615517409423861),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f12605 : AnnotatedLeaf := [⟨⟨27474254418654796,[0, 7, 2, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26545575137887664,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨18037764481385474,[0, 7, 2, 1, 4]⟩,.terminal⟩]
def t12605 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c12608 : Cut := ⟨12608,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-615517409423861),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,0)]⟩
def f12608 : AnnotatedLeaf := [⟨⟨27474254418654796,[0, 7, 2, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26545575137887664,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨18037764481385474,[0, 7, 2, 1, 4]⟩,.terminal⟩]
def t12608 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c12609 : Cut := ⟨12609,[(56593902016227524,66026219018932111),(206921454246831877,208690013684838987),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(-4305441243766195,-615508041936636),(-2039772595028460,-1359848396685640),(-6458161865649292,-5381801554707744),(2719696793371278,5439393586742556),(-4305441243766195,0)]⟩
def f12609 : AnnotatedLeaf := [⟨⟨27474254418654796,[0, 7, 2, 1, 3, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26545575137887664,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨18037764481385474,[0, 7, 2, 1, 4]⟩,.terminal⟩]
def t12609 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done .done) .done)
def c12722 : Cut := ⟨12722,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(4079545190056917,5439393586742556),(-1076360310941549,0)]⟩
def f12722 : AnnotatedLeaf := [⟨⟨36545198991615877,[2, 7, 10, 1, 11, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨2082879447380181,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33429515598931877,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t12722 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def c12789 : Cut := ⟨12789,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-8610882487532389),(-17678029156913310,-16318180760227671),(-11839963420357035,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-2152720621883098)]⟩
def f12789 : AnnotatedLeaf := [⟨⟨19235005153320537,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39772506514993655,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13050082369613743,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t12789 : CornerProof.Search := (.branch (2,0) (.branch (1,3) .done .done) .done)
def cuts : List Cut := [c12100,c12279,c12586,c12605,c12608,c12609,c12722,c12789]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12100,t12100,c12100.box),(f12279,t12279,c12279.box),(f12586,t12586,c12586.box),(f12605,t12605,c12605.box),(f12608,t12608,c12608.box),(f12609,t12609,c12609.box),(f12722,t12722,c12722.box),(f12789,t12789,c12789.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12100 : FifthStrict.CornerKernel.rawCheck f12100 t12100 c12100.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12100 : StrictCut c12100 := physical c12100 f12100 t12100 check12100
theorem check12279 : FifthStrict.CornerKernel.rawCheck f12279 t12279 c12279.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12279 : StrictCut c12279 := physical c12279 f12279 t12279 check12279
theorem check12586 : FifthStrict.CornerKernel.rawCheck f12586 t12586 c12586.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12586 : StrictCut c12586 := physical c12586 f12586 t12586 check12586
theorem check12605 : FifthStrict.CornerKernel.rawCheck f12605 t12605 c12605.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12605 : StrictCut c12605 := physical c12605 f12605 t12605 check12605
theorem check12608 : FifthStrict.CornerKernel.rawCheck f12608 t12608 c12608.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12608 : StrictCut c12608 := physical c12608 f12608 t12608 check12608
theorem check12609 : FifthStrict.CornerKernel.rawCheck f12609 t12609 c12609.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12609 : StrictCut c12609 := physical c12609 f12609 t12609 check12609
theorem check12722 : FifthStrict.CornerKernel.rawCheck f12722 t12722 c12722.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12722 : StrictCut c12722 := physical c12722 f12722 t12722 check12722
theorem check12789 : FifthStrict.CornerKernel.rawCheck f12789 t12789 c12789.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12789 : StrictCut c12789 := physical c12789 f12789 t12789 check12789
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12100
  · exact area12279
  · exact area12586
  · exact area12605
  · exact area12608
  · exact area12609
  · exact area12722
  · exact area12789
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0270
