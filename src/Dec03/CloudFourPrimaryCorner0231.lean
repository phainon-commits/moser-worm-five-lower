import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourPrimaryCorner0231
def c2319 : Cut := ⟨2319,[(68384298269608258,70742377520284405),(339563412097365133,340005551956866910),(6189958033024885,7074237752028440),(9518938776799473,10878787173485113),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f2319 : AnnotatedLeaf := [⟨⟨12142668345848832,[10, 1, 11, 8, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 5 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5515122538984704,[7, 10, 1, 11, 3, 5, 4, 12, 0, 9, 6, 2]⟩,(.cut 1 7 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 6 true) .terminal .terminal))⟩,⟨⟨2106758670192640,[1, 5, 12, 0, 9, 6, 2, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨28115751983101440,[2, 7, 10, 1, 11, 8, 4, 5, 12, 0, 9, 6]⟩,(.cut 2 8 true (.side 1 true) (.cut 0 3 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5806785588304896,[11, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 6 true (.side 12 true) (.cut 0 3 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5305510870635776,[1, 5, 12, 0, 6, 2, 7, 10]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨5862963737511168,[3, 5, 12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 5 true (.side 5 true) (.cut 1 4 true (.side 12 true) .terminal .terminal) (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨7202032303348480,[7, 1, 3, 5, 12, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩]
def t2319 : CornerProof.Search := (.branch (0,3) .done (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done) .done))))
def c14968 : Cut := ⟨14968,[(61887292611862537,63668139768255964),(85775132743344838,86659412462348393),(5305678314021330,6189958033024885),(15978218661056259,16318180760227669),(-6727251943384680,-6458161865649292),(5099431487571146,5439393586742556),(-9687242798473938,-9418152720738551),(2379734694199868,2719696793371278),(-2152720621883098,-1883630544147711)]⟩
def f14968 : AnnotatedLeaf := [⟨⟨13148016216314112,[12, 0, 9, 8, 2, 5, 10, 1, 11, 7]⟩,(.cut 1 6 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14754291115078144,[7, 12, 0, 8, 2, 5, 10, 1]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1265400762978816,[12, 0, 9, 8, 2, 5, 1, 7]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨16390382176195584,[9, 5, 10, 1, 11, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨733456435974656,[2, 1, 3, 4, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9310396880862208,[12, 0, 9, 5, 1, 3, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2370702729990144,[1, 3, 7, 12, 0, 9, 8, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1191848500189184,[1, 7, 12, 0, 2, 5]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12893099220345088,[9, 2, 10, 1, 3, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t14968 : CornerProof.Search := (.branch (0,0) .done (.branch (1,3) (.branch (2,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,1) .done (.branch (2,0) .done .done))) .done)) .done))
def c557 : Cut := ⟨557,[(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-21757574346970227,-16318180760227671),(6996342021120065,7534522176590839),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-2719696793371279,0),(260996208485076,4305441243766194)]⟩
def f557 : AnnotatedLeaf := [⟨⟨72057594037927936,[2, 10, 1, 11, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t557 : CornerProof.Search := (.branch (2,1) .done (.branch (2,3) .done (.branch (2,0) (.branch (0,3) (.branch (1,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done) .done) .done) .done)))
def c611 : Cut := ⟨611,[(16506554754733027,17096074567402063),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(8610882487532388,10763603109415485),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]⟩
def f611 : AnnotatedLeaf := [⟨⟨72057594037927936,[9, 2, 5, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t611 : CornerProof.Search := (.branch (2,3) (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done (.branch (1,0) .done (.branch (0,0) (.branch (0,1) (.branch (2,0) .done .done) .done) .done)))) .done) .done)
def c715 : Cut := ⟨715,[(61310060517579817,62489100142917890),(208690013684838987,209574293403842542),(5305678314021330,6189958033024885),(16318180760227669,16658142859399078),(-6996342021120067,-6727251943384680),(7139204082599604,7479166181771014),(-8610882487532389,-8543609968098543),(3399620991714097,3569602041299802),(-2219993141316945,-2152720621883098)]⟩
def f715 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 8, 10, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t715 : CornerProof.Search := (.branch (2,3) (.branch (1,0) (.branch (2,1) .done (.branch (1,1) (.branch (0,3) (.branch (0,0) .done (.branch (1,3) .done (.branch (0,1) .done .done))) .done) .done)) .done) .done)
def c743 : Cut := ⟨743,[(63668139768255964,66026219018932111),(206479314387330099,206921454246831877),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f743 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t743 : CornerProof.Search := (.branch (0,0) .done (.branch (2,0) (.branch (1,0) (.branch (0,3) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,1) (.branch (2,3) .done .done) .done) .done))) .done) .done))
def c838 : Cut := ⟨838,[(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(212227132560853208,219301370312881648),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(16318180760227669,21757574346970226),(-8610882487532389,-3906278922169032),(0,5439393586742556),(-12916323731298583,-8610882487532389)]⟩
def f838 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 11, 2, 8, 9, 3, 5, 6]⟩,(.cut 0 4 true (.side 11 true) .terminal .terminal)⟩]
def t838 : CornerProof.Search := (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done (.branch (2,3) (.branch (1,0) (.branch (0,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done) .done))) .done)
def c1204 : Cut := ⟨1204,[(61310060517579817,62489100142917890),(334257733783343802,336026293221350912),(3537118876014220,5305678314021330),(7479166181771014,8159090380113834),(-5112711476972357,-4843621399236970),(2039772595028458,2719696793371278),(-5381801554707744,-5247256515840051),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f1204 : AnnotatedLeaf := [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t1204 : CornerProof.Search := (.branch (2,1) .done (.branch (2,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (0,3) (.branch (2,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done)) .done) .done))))
def cuts : List Cut := [c2319,c14968,c557,c611,c715,c743,c838,c1204]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f2319,t2319,c2319.box),(f14968,t14968,c14968.box),(f557,t557,c557.box),(f611,t611,c611.box),(f715,t715,c715.box),(f743,t743,c743.box),(f838,t838,c838.box),(f1204,t1204,c1204.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check2319 : FifthStrict.CornerKernel.rawCheck f2319 t2319 c2319.box = true := check_of_batch batchCheckOK 0 rfl
theorem area2319 : StrictCut c2319 := physical c2319 f2319 t2319 check2319
theorem check14968 : FifthStrict.CornerKernel.rawCheck f14968 t14968 c14968.box = true := check_of_batch batchCheckOK 1 rfl
theorem area14968 : StrictCut c14968 := physical c14968 f14968 t14968 check14968
theorem check557 : FifthStrict.CornerKernel.rawCheck f557 t557 c557.box = true := check_of_batch batchCheckOK 2 rfl
theorem area557 : StrictCut c557 := physical c557 f557 t557 check557
theorem check611 : FifthStrict.CornerKernel.rawCheck f611 t611 c611.box = true := check_of_batch batchCheckOK 3 rfl
theorem area611 : StrictCut c611 := physical c611 f611 t611 check611
theorem check715 : FifthStrict.CornerKernel.rawCheck f715 t715 c715.box = true := check_of_batch batchCheckOK 4 rfl
theorem area715 : StrictCut c715 := physical c715 f715 t715 check715
theorem check743 : FifthStrict.CornerKernel.rawCheck f743 t743 c743.box = true := check_of_batch batchCheckOK 5 rfl
theorem area743 : StrictCut c743 := physical c743 f743 t743 check743
theorem check838 : FifthStrict.CornerKernel.rawCheck f838 t838 c838.box = true := check_of_batch batchCheckOK 6 rfl
theorem area838 : StrictCut c838 := physical c838 f838 t838 check838
theorem check1204 : FifthStrict.CornerKernel.rawCheck f1204 t1204 c1204.box = true := check_of_batch batchCheckOK 7 rfl
theorem area1204 : StrictCut c1204 := physical c1204 f1204 t1204 check1204
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area2319
  · exact area14968
  · exact area557
  · exact area611
  · exact area715
  · exact area743
  · exact area838
  · exact area1204
#print axioms covers
end FifthStrict.CloudFourPrimaryCorner0231
