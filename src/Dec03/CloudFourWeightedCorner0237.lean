import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0237
def c15676 : Cut := ⟨15676,[(9432317002704587,14148475504056880),(136179076726547474,137947636164554584),(7074237752028440,14148475504056880),(0,1359848396685639),(4305441243766194,5381801554707742),(-2719696793371279,0),(4305441243766194,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f15676 : AnnotatedLeaf := [⟨⟨26241180946356553,[8, 1, 6, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨45816413091571382,[4, 7, 0, 9, 8, 3, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t15676 : CornerProof.Search := (.branch (2,0) .done (.branch (1,0) .done .done))
def c15898 : Cut := ⟨15898,[(61310060517579817,66026219018932111),(335584153361849134,336026293221350912),(0,3537118876014220),(1359848396685639,2719696793371278),(-5112711476972357,-4843621399236970),(-1359848396685640,0),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f15898 : AnnotatedLeaf := [⟨⟨26184303869769783,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨45873290168158152,[0, 9, 2, 7, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩]
def t15898 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c15911 : Cut := ⟨15911,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15911 : AnnotatedLeaf := [⟨⟨5245307393950120,[0, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨66812286643977815,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15911 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) .done .done))
def c15926 : Cut := ⟨15926,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-4305441243766195,0),(0,5439393586742556),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15926 : AnnotatedLeaf := [⟨⟨31665124376131061,[0, 9, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40392469661796874,[0, 2, 1, 3, 5]⟩,.terminal⟩]
def t15926 : CornerProof.Search := (.branch (2,1) .done (.branch (0,3) .done .done))
def c15928 : Cut := ⟨15928,[(56593902016227524,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3229080932824647),(0,2719696793371278),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15928 : AnnotatedLeaf := [⟨⟨46558492315048272,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨25499101722879663,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t15928 : CornerProof.Search := (.branch (1,0) (.branch (0,0) .done .done) .done)
def c16360 : Cut := ⟨16360,[(63668139768255964,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-7534522176590841,-6996342021120067),(5439393586742556,8159090380113834),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-2152720621883098,0)]⟩
def f16360 : AnnotatedLeaf := [⟨⟨43717502558900019,[0, 5, 3, 4, 12]⟩,.terminal⟩,⟨⟨28340091479027916,[0, 9, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t16360 : CornerProof.Search := (.branch (2,1) (.branch (0,0) .done .done) .done)
def c16444 : Cut := ⟨16444,[(0,2358079250676146),(120262041784483484,122030601222490594),(0,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(0,1359848396685639),(9687242798473936,10763603109415485),(-5439393586742557,0),(0,4305441243766194)]⟩
def f16444 : AnnotatedLeaf := [⟨⟨32435669447729476,[0, 2, 5, 1, 6, 4, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨39621924590198459,[0, 2, 8, 5, 1, 6, 4, 7]⟩,(.rotate 5 .terminal)⟩]
def t16444 : CornerProof.Search := (.branch (0,3) (.branch (0,1) .done .done) .done)
def c16483 : Cut := ⟨16483,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(11558711371827932,12238635570170752),(8072702332061613,8610882487532388),(12238635570170752,12918559768513571),(9687242798473936,10763603109415485),(1359848396685639,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f16483 : AnnotatedLeaf := [⟨⟨28453705624296240,[0, 9, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨43603888413631695,[0, 9, 2, 8, 3, 1, 11, 6, 4, 12]⟩,(.cut 3 8 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16483 : CornerProof.Search := (.branch (2,1) (.branch (1,0) .done .done) .done)
def cuts : List Cut := [c15676,c15898,c15911,c15926,c15928,c16360,c16444,c16483]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15676,t15676,c15676.box),(f15898,t15898,c15898.box),(f15911,t15911,c15911.box),(f15926,t15926,c15926.box),(f15928,t15928,c15928.box),(f16360,t16360,c16360.box),(f16444,t16444,c16444.box),(f16483,t16483,c16483.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15676 : FifthStrict.CornerKernel.rawCheck f15676 t15676 c15676.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15676 : StrictCut c15676 := physical c15676 f15676 t15676 check15676
theorem check15898 : FifthStrict.CornerKernel.rawCheck f15898 t15898 c15898.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15898 : StrictCut c15898 := physical c15898 f15898 t15898 check15898
theorem check15911 : FifthStrict.CornerKernel.rawCheck f15911 t15911 c15911.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15911 : StrictCut c15911 := physical c15911 f15911 t15911 check15911
theorem check15926 : FifthStrict.CornerKernel.rawCheck f15926 t15926 c15926.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15926 : StrictCut c15926 := physical c15926 f15926 t15926 check15926
theorem check15928 : FifthStrict.CornerKernel.rawCheck f15928 t15928 c15928.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15928 : StrictCut c15928 := physical c15928 f15928 t15928 check15928
theorem check16360 : FifthStrict.CornerKernel.rawCheck f16360 t16360 c16360.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16360 : StrictCut c16360 := physical c16360 f16360 t16360 check16360
theorem check16444 : FifthStrict.CornerKernel.rawCheck f16444 t16444 c16444.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16444 : StrictCut c16444 := physical c16444 f16444 t16444 check16444
theorem check16483 : FifthStrict.CornerKernel.rawCheck f16483 t16483 c16483.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16483 : StrictCut c16483 := physical c16483 f16483 t16483 check16483
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15676
  · exact area15898
  · exact area15911
  · exact area15926
  · exact area15928
  · exact area16360
  · exact area16444
  · exact area16483
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0237
