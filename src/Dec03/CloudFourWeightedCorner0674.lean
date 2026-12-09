import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0674
def c15466 : Cut := ⟨15466,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15466 : AnnotatedLeaf := [⟨⟨26524225409522949,[0, 9, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6728832094364336,[2, 7, 1, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38804536534040650,[0, 2, 7, 10, 11, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t15466 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,3) .done .done))) .done)
def c15468 : Cut := ⟨15468,[(56593902016227524,61310060517579817),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f15468 : AnnotatedLeaf := [⟨⟨15052989488884465,[0, 9, 2, 3, 8, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12758089145901370,[2, 7, 3, 11, 4, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨44246515403142100,[2, 7, 3, 11, 4, 0]⟩,(.rotate 5 .terminal)⟩]
def t15468 : CornerProof.Search := (.branch (2,3) (.branch (0,3) .done (.branch (1,0) (.branch (2,0) .done .done) .done)) .done)
def c15514 : Cut := ⟨15514,[(56593902016227524,58951981266903670),(83122293586334172,84890853024341283),(0,7074237752028440),(16318180760227669,19037877553598947),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,5439393586742556),(-4305441243766195,0)]⟩
def f15514 : AnnotatedLeaf := [⟨⟨18887850669562775,[0, 9, 5, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7479629774837027,[0, 9, 2, 3, 1, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨45690113593528132,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t15514 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) .done .done))))
def c15548 : Cut := ⟨15548,[(56593902016227524,75458536021636699),(81353734148327062,83122293586334172),(212227132560853208,226375608064910089),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f15548 : AnnotatedLeaf := [⟨⟨8915253035257402,[0, 2, 1, 7, 10]⟩,.terminal⟩,⟨⟨49440195138848512,[0, 5, 3, 7, 10]⟩,.terminal⟩,⟨⟨13702145863822020,[0, 5, 12, 3, 7, 10]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t15548 : CornerProof.Search := (.branch (2,3) .done (.branch (0,0) (.branch (2,1) (.branch (2,0) .done .done) .done) .done))
def c15554 : Cut := ⟨15554,[(61310060517579817,66026219018932111),(83122293586334172,84890853024341283),(0,7074237752028440),(10878787173485113,13598483966856391),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-2152720621883098,0)]⟩
def f15554 : AnnotatedLeaf := [⟨⟨43753708041139564,[0, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22636395032867476,[0, 9, 5, 10, 1, 11, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨5667490963920895,[0, 5, 10, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩]
def t15554 : CornerProof.Search := (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done)
def c15606 : Cut := ⟨15606,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,10611356628042660),(-16318180760227671,-14958332363542032),(9687242798473936,10763603109415485),(-16318180760227671,-10878787173485114),(11839963420357033,12378143575827807),(-5439393586742557,0),(2152720621883097,6458161865649291)]⟩
def f15606 : AnnotatedLeaf := [⟨⟨22477795187526086,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1883689703432415,[0, 2, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨47696109146969433,[0, 8, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩]
def t15606 : CornerProof.Search := (.branch (2,3) .done (.branch (2,0) (.branch (1,3) (.branch (1,0) .done .done) .done) .done))
def c16186 : Cut := ⟨16186,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(5305678314021330,6189958033024885),(-16318180760227671,-13598483966856393),(-9687242798473938,-8610882487532389),(-10878787173485114,-6799241983428197),(-10763603109415486,-8610882487532389),(-4079545190056918,0),(-2152720621883098,-1614540466412324)]⟩
def f16186 : AnnotatedLeaf := [⟨⟨2357852955611171,[0, 9, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨57908941045162333,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11790800037154430,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16186 : CornerProof.Search := (.branch (2,3) (.branch (1,3) .done (.branch (0,0) .done (.branch (1,1) .done .done))) .done)
def c16314 : Cut := ⟨16314,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-5439393586742557,0),(-9149062643003164,-8610882487532389),(-5439393586742557,0),(-9687242798473938,-9149062643003164),(0,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f16314 : AnnotatedLeaf := [⟨⟨2808993665188615,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28584585662371765,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40664014710367554,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16314 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done)))
def cuts : List Cut := [c15466,c15468,c15514,c15548,c15554,c15606,c16186,c16314]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15466,t15466,c15466.box),(f15468,t15468,c15468.box),(f15514,t15514,c15514.box),(f15548,t15548,c15548.box),(f15554,t15554,c15554.box),(f15606,t15606,c15606.box),(f16186,t16186,c16186.box),(f16314,t16314,c16314.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15466 : FifthStrict.CornerKernel.rawCheck f15466 t15466 c15466.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15466 : StrictCut c15466 := physical c15466 f15466 t15466 check15466
theorem check15468 : FifthStrict.CornerKernel.rawCheck f15468 t15468 c15468.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15468 : StrictCut c15468 := physical c15468 f15468 t15468 check15468
theorem check15514 : FifthStrict.CornerKernel.rawCheck f15514 t15514 c15514.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15514 : StrictCut c15514 := physical c15514 f15514 t15514 check15514
theorem check15548 : FifthStrict.CornerKernel.rawCheck f15548 t15548 c15548.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15548 : StrictCut c15548 := physical c15548 f15548 t15548 check15548
theorem check15554 : FifthStrict.CornerKernel.rawCheck f15554 t15554 c15554.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15554 : StrictCut c15554 := physical c15554 f15554 t15554 check15554
theorem check15606 : FifthStrict.CornerKernel.rawCheck f15606 t15606 c15606.box = true := check_of_batch batchCheckOK 5 rfl
theorem area15606 : StrictCut c15606 := physical c15606 f15606 t15606 check15606
theorem check16186 : FifthStrict.CornerKernel.rawCheck f16186 t16186 c16186.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16186 : StrictCut c16186 := physical c16186 f16186 t16186 check16186
theorem check16314 : FifthStrict.CornerKernel.rawCheck f16314 t16314 c16314.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16314 : StrictCut c16314 := physical c16314 f16314 t16314 check16314
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15466
  · exact area15468
  · exact area15514
  · exact area15548
  · exact area15554
  · exact area15606
  · exact area16186
  · exact area16314
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0674
