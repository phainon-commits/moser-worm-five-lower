import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedCorner0944
def c29696 : Cut := ⟨29696,[(66026219018932111,68384298269608258),(337794852659358022,339563412097365133),(3537118876014220,10611356628042660),(2039772595028458,2719696793371278),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(-6458161865649292,-5381801554707744),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29696 : AnnotatedLeaf := [⟨⟨8517052259110336,[0, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2567399897837979,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47979129110553857,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12994012770425762,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t29696 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (2,0) (.branch (1,0) .done (.branch (0,1) (.branch (0,0) .done .done) .done)) .done)) .done)
def c29719 : Cut := ⟨29719,[(58362461454234633,58951981266903670),(310382181370247816,311266461089251372),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,8159090380113834),(-10763603109415486,-10225422953944712),(0,2719696793371278),(-2152720621883098,0)]⟩
def f29719 : AnnotatedLeaf := [⟨⟨2460769574583812,[0, 9, 2, 3, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25638735577124706,[2, 7, 3, 1, 5, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17670037429302547,[2, 10, 1, 4, 12, 0, 6, 7]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨26288051456916869,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t29719 : CornerProof.Search := (.branch (2,0) (.branch (0,0) (.branch (0,3) .done (.branch (2,1) (.branch (0,1) .done (.branch (1,0) .done .done)) .done)) .done) .done)
def c29883 : Cut := ⟨29883,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(215764251436867428,219301370312881648),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-21757574346970227,-5439393586742557),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f29883 : AnnotatedLeaf := [⟨⟨15764138510287870,[2, 7, 12, 1, 5, 11, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28327314831241178,[2, 7, 12, 1, 3, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 12 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨10731527474794563,[0, 2, 7, 12, 1, 8, 10, 11]⟩,.terminal⟩,⟨⟨17234613221604322,[2, 12, 1, 8, 10, 11, 0, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t29883 : CornerProof.Search := (.branch (2,3) .done (.branch (2,1) (.branch (1,3) .done .done) (.branch (1,3) (.branch (0,3) (.branch (1,1) .done .done) .done) .done)))
def c30698 : Cut := ⟨30698,[(4716158501352293,7074237752028440),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-1359848396685640,0),(7534522176590839,8610882487532388),(-5439393586742557,0),(9687242798473936,10763603109415485),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30698 : AnnotatedLeaf := [⟨⟨1456535384452121,[2, 1, 11, 6, 4, 7, 12, 9]⟩,.terminal⟩,⟨⟨21409710907432576,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31043528620419724,[9, 8, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18147819125623512,[0, 8, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t30698 : CornerProof.Search := (.branch (1,3) (.branch (1,1) (.branch (0,3) (.branch (1,0) .done (.branch (0,1) (.branch (2,3) .done .done) .done)) .done) .done) .done)
def c30731 : Cut := ⟨30731,[(0,589519812669036),(121146321503487039,122030601222490594),(7074237752028440,10611356628042660),(-679924198342820,0),(9418152720738549,9687242798473936),(2719696793371278,3399620991714097),(11301783264886259,11570873342621646),(-1359848396685640,0),(2152720621883097,3229080932824645)]⟩
def f30731 : AnnotatedLeaf := [⟨⟨3767160135606172,[4, 7, 12, 0, 9, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨18164223397194217,[4, 7, 12, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨11447239012441597,[4, 12, 0, 2, 5, 10, 1, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨38678971492685948,[4, 7, 0, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t30731 : CornerProof.Search := (.branch (2,0) (.branch (2,3) (.branch (1,1) (.branch (0,1) .done (.branch (1,3) .done (.branch (0,3) .done .done))) .done) .done) .done)
def c31406 : Cut := ⟨31406,[(66026219018932111,70742377520284405),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-8610882487532389,-6458161865649292),(10878787173485113,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f31406 : AnnotatedLeaf := [⟨⟨5277212196024317,[0, 6, 2, 7, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12571713272357894,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44462813754047511,[0, 9, 6, 2, 7, 10, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9745854815498212,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31406 : CornerProof.Search := (.branch (0,3) (.branch (1,3) .done (.branch (1,0) (.branch (2,3) .done (.branch (2,0) (.branch (0,0) .done .done) .done)) .done)) .done)
def c32227 : Cut := ⟨32227,[(56593902016227524,61310060517579817),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f32227 : AnnotatedLeaf := [⟨⟨8997981287023690,[0, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8659313477349190,[0, 9, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨40067639288078260,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14332659985476795,[0, 9, 8, 2, 5, 10, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t32227 : CornerProof.Search := (.branch (1,0) (.branch (0,3) .done (.branch (0,0) .done (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done)))) .done)
def c32312 : Cut := ⟨32312,[(0,1179039625338073),(122030601222490594,123799160660497704),(7074237752028440,8842797190035550),(-17678029156913310,-16998104958570491),(9149062643003162,9687242798473936),(-12918559768513574,-12238635570170754),(10763603109415485,11301783264886259),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f32312 : AnnotatedLeaf := [⟨⟨27770309456885492,[0, 2, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨6589643772223229,[7, 0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨4004274151584071,[4, 7, 12, 9, 10, 1, 6]⟩,.terminal⟩,⟨⟨33693366657235142,[9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32312 : CornerProof.Search := (.branch (2,1) (.branch (1,1) .done (.branch (0,3) (.branch (0,1) (.branch (2,0) .done (.branch (1,3) .done .done)) .done) .done)) .done)
def cuts : List Cut := [c29696,c29719,c29883,c30698,c30731,c31406,c32227,c32312]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f29696,t29696,c29696.box),(f29719,t29719,c29719.box),(f29883,t29883,c29883.box),(f30698,t30698,c30698.box),(f30731,t30731,c30731.box),(f31406,t31406,c31406.box),(f32227,t32227,c32227.box),(f32312,t32312,c32312.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check29696 : FifthStrict.CornerKernel.rawCheck f29696 t29696 c29696.box = true := check_of_batch batchCheckOK 0 rfl
theorem area29696 : StrictCut c29696 := physical c29696 f29696 t29696 check29696
theorem check29719 : FifthStrict.CornerKernel.rawCheck f29719 t29719 c29719.box = true := check_of_batch batchCheckOK 1 rfl
theorem area29719 : StrictCut c29719 := physical c29719 f29719 t29719 check29719
theorem check29883 : FifthStrict.CornerKernel.rawCheck f29883 t29883 c29883.box = true := check_of_batch batchCheckOK 2 rfl
theorem area29883 : StrictCut c29883 := physical c29883 f29883 t29883 check29883
theorem check30698 : FifthStrict.CornerKernel.rawCheck f30698 t30698 c30698.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30698 : StrictCut c30698 := physical c30698 f30698 t30698 check30698
theorem check30731 : FifthStrict.CornerKernel.rawCheck f30731 t30731 c30731.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30731 : StrictCut c30731 := physical c30731 f30731 t30731 check30731
theorem check31406 : FifthStrict.CornerKernel.rawCheck f31406 t31406 c31406.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31406 : StrictCut c31406 := physical c31406 f31406 t31406 check31406
theorem check32227 : FifthStrict.CornerKernel.rawCheck f32227 t32227 c32227.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32227 : StrictCut c32227 := physical c32227 f32227 t32227 check32227
theorem check32312 : FifthStrict.CornerKernel.rawCheck f32312 t32312 c32312.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32312 : StrictCut c32312 := physical c32312 f32312 t32312 check32312
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area29696
  · exact area29719
  · exact area29883
  · exact area30698
  · exact area30731
  · exact area31406
  · exact area32227
  · exact area32312
#print axioms covers
end FifthStrict.CloudFourWeightedCorner0944
