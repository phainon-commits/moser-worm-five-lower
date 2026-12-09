import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0487
def c16765 : Cut := ⟨16765,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-16318180760227671,-10878787173485114),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f16765 : AnnotatedLeaf := [⟨⟨18183207835034637,[0, 6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨1823835495290374,[0, 6, 2, 1, 4]⟩,.terminal⟩,⟨⟨52050550707602923,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩]
def t16765 : CornerProof.Search := (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done))
def c16895 : Cut := ⟨16895,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16895 : AnnotatedLeaf := [⟨⟨28488166231896156,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9130350294637829,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34439077511393949,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16895 : CornerProof.Search := (.branch (2,1) (.branch (2,0) (.branch (0,0) .done .done) .done) .done)
def c17058 : Cut := ⟨17058,[(61310060517579817,63668139768255964),(84890853024341283,86659412462348393),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f17058 : AnnotatedLeaf := [⟨⟨26080655145641717,[0, 9, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34506652978967530,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11470285913318688,[0, 9, 8, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17058 : CornerProof.Search := (.branch (1,1) .done (.branch (1,0) .done (.branch (2,0) .done .done)))
def c17075 : Cut := ⟨17075,[(63668139768255964,66026219018932111),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,19037877553598947),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f17075 : AnnotatedLeaf := [⟨⟨28484092383759628,[0, 8, 5, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨24764871877236513,[0, 8, 2, 10, 3, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨18808629776931794,[0, 9, 5, 10, 3, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17075 : CornerProof.Search := (.branch (2,0) (.branch (2,1) .done (.branch (1,0) .done .done)) .done)
def c17119 : Cut := ⟨17119,[(0,2358079250676146),(123799160660497704,125567720098504814),(0,14148475504056880),(-15638256561884852,-14958332363542032),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,9687242798473936),(-5439393586742557,-1359848396685640),(0,6458161865649291)]⟩
def f17119 : AnnotatedLeaf := [⟨⟨1485897629043478,[7, 0, 2, 8, 10, 1, 4]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨5830475513859492,[0, 2, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨64741220895024964,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t17119 : CornerProof.Search := (.branch (2,0) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)
def c17200 : Cut := ⟨17200,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-6996342021120067,-6458161865649292),(-19037877553598949,-16318180760227671),(-11838941643673577,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f17200 : AnnotatedLeaf := [⟨⟨48434387692648793,[0, 2, 10, 1, 11, 6, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3042705839342990,[4, 0, 8, 5, 10, 1]⟩,.terminal⟩,⟨⟨20580500505936152,[4, 7, 8, 5, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩]
def t17200 : CornerProof.Search := (.branch (2,0) (.branch (1,1) (.branch (2,3) .done .done) .done) .done)
def c17308 : Cut := ⟨17308,[(9432317002704587,14148475504056880),(134410517288540364,141484755040568805),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(8610882487532388,12916323731298582),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-2719696793371279,-1359848396685640),(0,4305441243766194)]⟩
def f17308 : AnnotatedLeaf := [⟨⟨30459939426510911,[9, 8, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨1014513133863606,[0, 8, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨40583141477553417,[0, 2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t17308 : CornerProof.Search := (.branch (2,3) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def c17326 : Cut := ⟨17326,[(58951981266903670,66026219018932111),(208690013684838987,212227132560853208),(3537118876014220,5305678314021330),(13598483966856391,16318180760227669),(-8610882487532389,-5381801554707744),(5439393586742556,6119317785085375),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f17326 : AnnotatedLeaf := [⟨⟨2808255216155921,[0, 9, 8, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨19995617157638418,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨49253721664133596,[0, 9, 7, 8, 10, 1, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t17326 : CornerProof.Search := (.branch (1,0) .done (.branch (1,1) .done (.branch (1,3) .done .done)))
def cuts : List Cut := [c16765,c16895,c17058,c17075,c17119,c17200,c17308,c17326]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16765,t16765,c16765.box),(f16895,t16895,c16895.box),(f17058,t17058,c17058.box),(f17075,t17075,c17075.box),(f17119,t17119,c17119.box),(f17200,t17200,c17200.box),(f17308,t17308,c17308.box),(f17326,t17326,c17326.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16765 : FifthStrict.CornerKernel.rawCheck f16765 t16765 c16765.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16765 : StrictCut c16765 := physical c16765 f16765 t16765 check16765
theorem check16895 : FifthStrict.CornerKernel.rawCheck f16895 t16895 c16895.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16895 : StrictCut c16895 := physical c16895 f16895 t16895 check16895
theorem check17058 : FifthStrict.CornerKernel.rawCheck f17058 t17058 c17058.box = true := check_of_batch batchCheckOK 2 rfl
theorem area17058 : StrictCut c17058 := physical c17058 f17058 t17058 check17058
theorem check17075 : FifthStrict.CornerKernel.rawCheck f17075 t17075 c17075.box = true := check_of_batch batchCheckOK 3 rfl
theorem area17075 : StrictCut c17075 := physical c17075 f17075 t17075 check17075
theorem check17119 : FifthStrict.CornerKernel.rawCheck f17119 t17119 c17119.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17119 : StrictCut c17119 := physical c17119 f17119 t17119 check17119
theorem check17200 : FifthStrict.CornerKernel.rawCheck f17200 t17200 c17200.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17200 : StrictCut c17200 := physical c17200 f17200 t17200 check17200
theorem check17308 : FifthStrict.CornerKernel.rawCheck f17308 t17308 c17308.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17308 : StrictCut c17308 := physical c17308 f17308 t17308 check17308
theorem check17326 : FifthStrict.CornerKernel.rawCheck f17326 t17326 c17326.box = true := check_of_batch batchCheckOK 7 rfl
theorem area17326 : StrictCut c17326 := physical c17326 f17326 t17326 check17326
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16765
  · exact area16895
  · exact area17058
  · exact area17075
  · exact area17119
  · exact area17200
  · exact area17308
  · exact area17326
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0487
