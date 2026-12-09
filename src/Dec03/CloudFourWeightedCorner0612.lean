import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0612
def c15424 : Cut := ⟨15424,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-8159090380113836,-6799241983428197),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f15424 : AnnotatedLeaf := [⟨⟨3132649854470738,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15110215741461726,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6662199421688948,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16373470968105065,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17245301201817677,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13533756850383779,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t15424 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (1,0) .done .done)) .done)
def c15469 : Cut := ⟨15469,[(66026219018932111,70742377520284405),(343100530973379353,344869090411386463),(0,7074237752028440),(0,679924198342819),(-8610882487532389,-5381801554707744),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f15469 : AnnotatedLeaf := [⟨⟨439557520584447,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨7332581489875487,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7206886888966705,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25901933289222830,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14904801389420803,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16271833459857662,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t15469 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (2,0) .done .done) .done) .done)
def c15724 : Cut := ⟨15724,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(14958332363542030,15638256561884849),(-6996342021120067,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f15724 : AnnotatedLeaf := [⟨⟨7622609270652880,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27853354464919918,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16439480424360890,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8174990897044620,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9337854187900880,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨2629304793048745,[2, 10, 1, 11, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t15724 : CornerProof.Search := (.branch (2,3) (.branch (1,0) .done (.branch (1,3) .done .done)) .done)
def c15767 : Cut := ⟨15767,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-10763603109415486,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f15767 : AnnotatedLeaf := [⟨⟨24294591088224520,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1636525166295700,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8870928688697669,[0, 2, 10, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7074189803126911,[0, 7, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9069791723514067,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21111567568069067,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t15767 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) .done (.branch (0,3) .done .done)))
def c15877 : Cut := ⟨15877,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,7074237752028440),(2719696793371278,3399620991714097),(-5381801554707744,-4843621399236970),(-2719696793371279,0),(-6458161865649292,-5381801554707744),(0,4079545190056917),(-3229080932824647,0)]⟩
def f15877 : AnnotatedLeaf := [⟨⟨3333509971972058,[0, 6, 2, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨7173104782845354,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨8547854727381584,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33111416230241355,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5438501951512433,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨14453206373975150,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t15877 : CornerProof.Search := (.branch (2,0) (.branch (0,1) .done (.branch (1,3) .done .done)) .done)
def c16142 : Cut := ⟨16142,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,0),(-4305441243766195,0)]⟩
def f16142 : AnnotatedLeaf := [⟨⟨894793908940420,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩,⟨⟨1025064311185798,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨26259079115966851,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27915381281579796,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨523402584085476,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15439872836169593,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t16142 : CornerProof.Search := (.branch (0,3) (.branch (0,1) (.branch (1,0) .done .done) .done) .done)
def c16158 : Cut := ⟨16158,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-12918559768513574,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16158 : AnnotatedLeaf := [⟨⟨19539856838516195,[2, 1, 11, 8, 4, 0, 6]⟩,.terminal⟩,⟨⟨20494543722584248,[6, 2, 10, 1, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6468940528795860,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8617295036941011,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7999925675292781,[6, 2, 1, 3, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨8937032235797837,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t16158 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,1) .done .done) .done))
def c16159 : Cut := ⟨16159,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(3537118876014220,5305678314021330),(-12918559768513574,-12238635570170754),(-7534522176590841,-6458161865649292),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f16159 : AnnotatedLeaf := [⟨⟨110901249021290,[6, 2, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨9622122630981727,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18440154713405313,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9442313209116215,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨14534287596480340,[0, 9, 6, 2, 1, 11, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨19907814638923047,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16159 : CornerProof.Search := (.branch (1,0) .done (.branch (0,0) (.branch (2,0) .done .done) .done))
def cuts : List Cut := [c15424,c15469,c15724,c15767,c15877,c16142,c16158,c16159]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15424,t15424,c15424.box),(f15469,t15469,c15469.box),(f15724,t15724,c15724.box),(f15767,t15767,c15767.box),(f15877,t15877,c15877.box),(f16142,t16142,c16142.box),(f16158,t16158,c16158.box),(f16159,t16159,c16159.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15424 : FifthStrict.CornerKernel.rawCheck f15424 t15424 c15424.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15424 : StrictCut c15424 := physical c15424 f15424 t15424 check15424
theorem check15469 : FifthStrict.CornerKernel.rawCheck f15469 t15469 c15469.box = true := check_of_batch batchCheckOK 1 rfl
theorem area15469 : StrictCut c15469 := physical c15469 f15469 t15469 check15469
theorem check15724 : FifthStrict.CornerKernel.rawCheck f15724 t15724 c15724.box = true := check_of_batch batchCheckOK 2 rfl
theorem area15724 : StrictCut c15724 := physical c15724 f15724 t15724 check15724
theorem check15767 : FifthStrict.CornerKernel.rawCheck f15767 t15767 c15767.box = true := check_of_batch batchCheckOK 3 rfl
theorem area15767 : StrictCut c15767 := physical c15767 f15767 t15767 check15767
theorem check15877 : FifthStrict.CornerKernel.rawCheck f15877 t15877 c15877.box = true := check_of_batch batchCheckOK 4 rfl
theorem area15877 : StrictCut c15877 := physical c15877 f15877 t15877 check15877
theorem check16142 : FifthStrict.CornerKernel.rawCheck f16142 t16142 c16142.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16142 : StrictCut c16142 := physical c16142 f16142 t16142 check16142
theorem check16158 : FifthStrict.CornerKernel.rawCheck f16158 t16158 c16158.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16158 : StrictCut c16158 := physical c16158 f16158 t16158 check16158
theorem check16159 : FifthStrict.CornerKernel.rawCheck f16159 t16159 c16159.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16159 : StrictCut c16159 := physical c16159 f16159 t16159 check16159
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15424
  · exact area15469
  · exact area15724
  · exact area15767
  · exact area15877
  · exact area16142
  · exact area16158
  · exact area16159
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0612
