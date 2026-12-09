import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner1005
def c15422 : Cut := ⟨15422,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f15422 : AnnotatedLeaf := [⟨⟨2563077165334721,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8865012192631415,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25878013868817547,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16484409575707046,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15954049614214066,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2313031621223137,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t15422 : CornerProof.Search := (.branch (2,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (1,3) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,1) .done .done) .done))) .done)))
def c16430 : Cut := ⟨16430,[(66026219018932111,70742377520284405),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-2152720621883098,0)]⟩
def f16430 : AnnotatedLeaf := [⟨⟨13671545336850813,[0, 9, 8, 2, 3, 7, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1279920349247635,[0, 8, 5, 1, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨24362708381210380,[0, 9, 8, 5, 10, 3, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20044907526366623,[0, 9, 8, 2, 10, 3, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4374643415899824,[0, 5, 10, 11, 7, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩,⟨⟨8323869028352658,[0, 9, 5, 1, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩]
def t16430 : CornerProof.Search := (.branch (2,3) .done (.branch (0,3) (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)) .done) .done))
def c16719 : Cut := ⟨16719,[(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-6458161865649292,-843914041790239)]⟩
def f16719 : AnnotatedLeaf := [⟨⟨21430431594431772,[6, 2, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15080421685899937,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨2092195343459976,[6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20389130904828077,[4, 9, 6, 2, 7, 1, 3]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9343811126486212,[4, 0, 9, 6, 2, 1, 8]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3721603382821959,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 3 true (.side 2 true) .terminal (.cut 1 3 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal)))⟩]
def t16719 : CornerProof.Search := (.branch (0,0) (.branch (1,0) .done (.branch (1,3) (.branch (2,0) (.branch (2,3) (.branch (0,1) (.branch (0,3) .done .done) .done) .done) .done) .done)) .done)
def c16919 : Cut := ⟨16919,[(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(0,7074237752028440),(0,8159090380113834),(-10763603109415486,-8610882487532389),(0,8159090380113834),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f16919 : AnnotatedLeaf := [⟨⟨12956715615636543,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18557998404830726,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11292860445074137,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7915690708150414,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7694769114416748,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 4 8 true (.side 1 true) .terminal (.cut 0 2 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13639559749819366,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t16919 : CornerProof.Search := (.branch (0,3) .done (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) .done (.branch (2,3) .done (.branch (1,0) (.branch (1,1) .done .done) .done))))))
def c17343 : Cut := ⟨17343,[(61310060517579817,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(4079545190056917,4759469388399736),(-3229080932824647,-2152720621883098)]⟩
def f17343 : AnnotatedLeaf := [⟨⟨17709681175060974,[0, 8, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35385980372580422,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3058229212943039,[2, 10, 11, 6, 12, 0]⟩,.terminal⟩,⟨⟨9710014674934614,[0, 9, 8, 10, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨2722693241807137,[2, 10, 3, 6, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3470995360601747,[0, 9, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t17343 : CornerProof.Search := (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (2,2) (.branch (0,3) (.branch (2,3) .done .done) .done) .done) .done)) .done))
def c17423 : Cut := ⟨17423,[(0,9432317002704587),(311266461089251372,314803579965265592),(0,14148475504056880),(-16318180760227671,-13598483966856393),(10763603109415485,11301783264886259),(-10198862975142295,-9518938776799475),(12916323731298582,16959684299789430),(-5439393586742557,0),(0,4305441243766194)]⟩
def f17423 : AnnotatedLeaf := [⟨⟨3073908293844795,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3454575088757750,[4, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨16731430646421053,[0, 7, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25625355444285941,[5, 9, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1127552476831842,[0, 7, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22044772087786552,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t17423 : CornerProof.Search := (.branch (1,3) (.branch (2,3) (.branch (0,1) (.branch (2,2) (.branch (2,0) (.branch (0,3) .done (.branch (0,0) .done .done)) .done) .done) .done) .done) .done)
def c17449 : Cut := ⟨17449,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-1614540466412324,-1076360310941549)]⟩
def f17449 : AnnotatedLeaf := [⟨⟨8550688960180023,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5104675758200433,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12234846817905035,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23895646380561353,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1394787790969140,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 8 true) .terminal .terminal))⟩,⟨⟨20876948330111949,[0, 9, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t17449 : CornerProof.Search := (.branch (1,3) (.branch (0,3) .done (.branch (0,0) (.branch (2,1) .done (.branch (2,0) .done .done)) (.branch (2,1) .done (.branch (2,0) .done .done)))) .done)
def c18161 : Cut := ⟨18161,[(4716158501352293,7074237752028440),(125567720098504814,127336279536511924),(0,14148475504056880),(-12238635570170754,-10878787173485114),(8610882487532388,9687242798473936),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,0),(0,6458161865649291)]⟩
def f18161 : AnnotatedLeaf := [⟨⟨18306150916715081,[9, 8, 5, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1399758539978659,[9, 10, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨533258910028359,[7, 0, 8, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34312734464196420,[7, 0, 2, 5, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨15342297774585390,[9, 8, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2163393432424024,[7, 0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t18161 : CornerProof.Search := (.branch (0,3) (.branch (1,0) .done (.branch (2,2) (.branch (1,3) .done (.branch (0,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done))) .done)) .done)
def cuts : List Cut := [c15422,c16430,c16719,c16919,c17343,c17423,c17449,c18161]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f15422,t15422,c15422.box),(f16430,t16430,c16430.box),(f16719,t16719,c16719.box),(f16919,t16919,c16919.box),(f17343,t17343,c17343.box),(f17423,t17423,c17423.box),(f17449,t17449,c17449.box),(f18161,t18161,c18161.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check15422 : FifthStrict.CornerKernel.rawCheck f15422 t15422 c15422.box = true := check_of_batch batchCheckOK 0 rfl
theorem area15422 : StrictCut c15422 := physical c15422 f15422 t15422 check15422
theorem check16430 : FifthStrict.CornerKernel.rawCheck f16430 t16430 c16430.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16430 : StrictCut c16430 := physical c16430 f16430 t16430 check16430
theorem check16719 : FifthStrict.CornerKernel.rawCheck f16719 t16719 c16719.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16719 : StrictCut c16719 := physical c16719 f16719 t16719 check16719
theorem check16919 : FifthStrict.CornerKernel.rawCheck f16919 t16919 c16919.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16919 : StrictCut c16919 := physical c16919 f16919 t16919 check16919
theorem check17343 : FifthStrict.CornerKernel.rawCheck f17343 t17343 c17343.box = true := check_of_batch batchCheckOK 4 rfl
theorem area17343 : StrictCut c17343 := physical c17343 f17343 t17343 check17343
theorem check17423 : FifthStrict.CornerKernel.rawCheck f17423 t17423 c17423.box = true := check_of_batch batchCheckOK 5 rfl
theorem area17423 : StrictCut c17423 := physical c17423 f17423 t17423 check17423
theorem check17449 : FifthStrict.CornerKernel.rawCheck f17449 t17449 c17449.box = true := check_of_batch batchCheckOK 6 rfl
theorem area17449 : StrictCut c17449 := physical c17449 f17449 t17449 check17449
theorem check18161 : FifthStrict.CornerKernel.rawCheck f18161 t18161 c18161.box = true := check_of_batch batchCheckOK 7 rfl
theorem area18161 : StrictCut c18161 := physical c18161 f18161 t18161 check18161
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area15422
  · exact area16430
  · exact area16719
  · exact area16919
  · exact area17343
  · exact area17423
  · exact area17449
  · exact area18161
#print axioms covers
end FifthStrict.CloudFourWeightedCorner1005
