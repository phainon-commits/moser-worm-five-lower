import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0310
def c19790 : Cut := ⟨19790,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(0,3537118876014220),(-4079545190056918,-2719696793371279),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2248734483634874)]⟩
def f19790 : AnnotatedLeaf := [⟨⟨26017725231155761,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨29292269533844351,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16747599272927822,[2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 4 .terminal)⟩]
def t19790 : CornerProof.Search := .done
def c19812 : Cut := ⟨19812,[(70742377520284405,71921417145622478),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-8610882487532389,-8072702332061615),(-5439393586742557,-4079545190056918),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-2152720621883098,0)]⟩
def f19812 : AnnotatedLeaf := [⟨⟨38984699758513078,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9937031673185512,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23135862606229344,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19812 : CornerProof.Search := .done
def c19851 : Cut := ⟨19851,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(0,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19851 : AnnotatedLeaf := [⟨⟨22847785640695339,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8661302339002231,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨40548506058230365,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t19851 : CornerProof.Search := .done
def c19860 : Cut := ⟨19860,[(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f19860 : AnnotatedLeaf := [⟨⟨14151369636118426,[2, 7, 10, 1, 11, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23412424696178494,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34493799705631015,[2, 7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩]
def t19860 : CornerProof.Search := .done
def c19869 : Cut := ⟨19869,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19869 : AnnotatedLeaf := [⟨⟨1847942651606139,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨883616695241226,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨69326034691080569,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19869 : CornerProof.Search := .done
def c19870 : Cut := ⟨19870,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f19870 : AnnotatedLeaf := [⟨⟨14778410351865644,[0, 6, 2, 10, 11, 8, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨38893514187907406,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18385669498154884,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19870 : CornerProof.Search := .done
def c19873 : Cut := ⟨19873,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(2719696793371278,5439393586742556),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19873 : AnnotatedLeaf := [⟨⟨1847942651606139,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨883616695241226,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨69326034691080569,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t19873 : CornerProof.Search := .done
def c19886 : Cut := ⟨19886,[(0,9432317002704587),(374934600857507334,382008838609535774),(3537118876014220,7074237752028440),(19037877553598947,21757574346970226),(8610882487532388,12916323731298582),(16318180760227669,19037877553598947),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]⟩
def f19886 : AnnotatedLeaf := [⟨⟨9606226346220641,[0, 9, 10, 3, 8, 4, 5, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨45124892961768718,[0, 9, 6, 3, 8, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨17326474729938576,[0, 2, 3, 8, 5, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩]
def t19886 : CornerProof.Search := .done
def c19892 : Cut := ⟨19892,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19892 : AnnotatedLeaf := [⟨⟨35155726926260781,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨81461109978416,[2, 7, 10, 11, 1, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨36820406001688738,[0, 9, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t19892 : CornerProof.Search := .done
def c19894 : Cut := ⟨19894,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19894 : AnnotatedLeaf := [⟨⟨35174173921663000,[0, 9, 2, 7, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19054976388318584,[0, 2, 7, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17828443727946351,[0, 9, 6, 2, 7, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t19894 : CornerProof.Search := .done
def c19897 : Cut := ⟨19897,[(63668139768255964,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,11558711371827932),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19897 : AnnotatedLeaf := [⟨⟨42649489543767012,[0, 9, 6, 2, 7, 3, 1, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩,⟨⟨19362816878399747,[0, 2, 7, 3, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨10045287615761175,[0, 9, 2, 7, 3, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19897 : CornerProof.Search := .done
def c19900 : Cut := ⟨19900,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,11218749272656522),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19900 : AnnotatedLeaf := [⟨⟨28003974940527923,[0, 9, 6, 2, 7, 3, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26546305801891209,[0, 9, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17507313295508802,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t19900 : CornerProof.Search := .done
def c19907 : Cut := ⟨19907,[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19907 : AnnotatedLeaf := [⟨⟨15119161562756563,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16770075982063291,[0, 6, 2, 10, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40168356493108081,[0, 6, 2, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19907 : CornerProof.Search := .done
def c19908 : Cut := ⟨19908,[(66026219018932111,70742377520284405),(353711887601422013,360786125353450453),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19908 : AnnotatedLeaf := [⟨⟨23390380692895223,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35129645643196886,[0, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨13537567701835825,[0, 6, 2, 3, 8, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t19908 : CornerProof.Search := .done
def c19909 : Cut := ⟨19909,[(66026219018932111,70742377520284405),(360786125353450453,367860363105478894),(7074237752028440,14148475504056880),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]⟩
def f19909 : AnnotatedLeaf := [⟨⟨4309663170258470,[0, 6, 2, 1, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5344506345473562,[0, 6, 2, 10, 11, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨62403424522195903,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t19909 : CornerProof.Search := .done
def c19923 : Cut := ⟨19923,[(9432317002704587,14148475504056880),(84890853024341283,99039328528398163),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,17221764975064777),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f19923 : AnnotatedLeaf := [⟨⟨26743731458565470,[4, 8, 0, 5, 1, 11]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨20708942251268979,[4, 8, 9, 1, 11, 6]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24604920328093486,[9, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩]
def t19923 : CornerProof.Search := .done
def c19931 : Cut := ⟨19931,[(14148475504056880,18864634005409174),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]⟩
def f19931 : AnnotatedLeaf := [⟨⟨25915385937626552,[7, 0, 2, 5, 1, 11]⟩,(.rotate 1 .terminal)⟩,⟨⟨28145300562965789,[4, 8, 0, 2, 5, 10, 1]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17996907537335593,[7, 0, 2, 5, 10, 1, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19931 : CornerProof.Search := .done
def c19938 : Cut := ⟨19938,[(56593902016227524,58951981266903670),(14148475504056880,21222713256085320),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-8610882487532389,-6458161865649292),(-16318180760227671,-13598483966856393),(-12330764987171931,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f19938 : AnnotatedLeaf := [⟨⟨35649217933813682,[4, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16231963993076477,[0, 5, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨20176412111037776,[0, 2, 10, 1, 7, 4]⟩,.terminal⟩]
def t19938 : CornerProof.Search := .done
def cuts : List Cut := [c19790,c19812,c19851,c19860,c19869,c19870,c19873,c19886,c19892,c19894,c19897,c19900,c19907,c19908,c19909,c19923,c19931,c19938]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19790,t19790,c19790.box),(f19812,t19812,c19812.box),(f19851,t19851,c19851.box),(f19860,t19860,c19860.box),(f19869,t19869,c19869.box),(f19870,t19870,c19870.box),(f19873,t19873,c19873.box),(f19886,t19886,c19886.box),(f19892,t19892,c19892.box),(f19894,t19894,c19894.box),(f19897,t19897,c19897.box),(f19900,t19900,c19900.box),(f19907,t19907,c19907.box),(f19908,t19908,c19908.box),(f19909,t19909,c19909.box),(f19923,t19923,c19923.box),(f19931,t19931,c19931.box),(f19938,t19938,c19938.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19790 : FifthStrict.CornerKernel.rawCheck f19790 t19790 c19790.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19790 : StrictCut c19790 := physical c19790 f19790 t19790 check19790
theorem check19812 : FifthStrict.CornerKernel.rawCheck f19812 t19812 c19812.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19812 : StrictCut c19812 := physical c19812 f19812 t19812 check19812
theorem check19851 : FifthStrict.CornerKernel.rawCheck f19851 t19851 c19851.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19851 : StrictCut c19851 := physical c19851 f19851 t19851 check19851
theorem check19860 : FifthStrict.CornerKernel.rawCheck f19860 t19860 c19860.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19860 : StrictCut c19860 := physical c19860 f19860 t19860 check19860
theorem check19869 : FifthStrict.CornerKernel.rawCheck f19869 t19869 c19869.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19869 : StrictCut c19869 := physical c19869 f19869 t19869 check19869
theorem check19870 : FifthStrict.CornerKernel.rawCheck f19870 t19870 c19870.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19870 : StrictCut c19870 := physical c19870 f19870 t19870 check19870
theorem check19873 : FifthStrict.CornerKernel.rawCheck f19873 t19873 c19873.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19873 : StrictCut c19873 := physical c19873 f19873 t19873 check19873
theorem check19886 : FifthStrict.CornerKernel.rawCheck f19886 t19886 c19886.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19886 : StrictCut c19886 := physical c19886 f19886 t19886 check19886
theorem check19892 : FifthStrict.CornerKernel.rawCheck f19892 t19892 c19892.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19892 : StrictCut c19892 := physical c19892 f19892 t19892 check19892
theorem check19894 : FifthStrict.CornerKernel.rawCheck f19894 t19894 c19894.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19894 : StrictCut c19894 := physical c19894 f19894 t19894 check19894
theorem check19897 : FifthStrict.CornerKernel.rawCheck f19897 t19897 c19897.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19897 : StrictCut c19897 := physical c19897 f19897 t19897 check19897
theorem check19900 : FifthStrict.CornerKernel.rawCheck f19900 t19900 c19900.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19900 : StrictCut c19900 := physical c19900 f19900 t19900 check19900
theorem check19907 : FifthStrict.CornerKernel.rawCheck f19907 t19907 c19907.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19907 : StrictCut c19907 := physical c19907 f19907 t19907 check19907
theorem check19908 : FifthStrict.CornerKernel.rawCheck f19908 t19908 c19908.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19908 : StrictCut c19908 := physical c19908 f19908 t19908 check19908
theorem check19909 : FifthStrict.CornerKernel.rawCheck f19909 t19909 c19909.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19909 : StrictCut c19909 := physical c19909 f19909 t19909 check19909
theorem check19923 : FifthStrict.CornerKernel.rawCheck f19923 t19923 c19923.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19923 : StrictCut c19923 := physical c19923 f19923 t19923 check19923
theorem check19931 : FifthStrict.CornerKernel.rawCheck f19931 t19931 c19931.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19931 : StrictCut c19931 := physical c19931 f19931 t19931 check19931
theorem check19938 : FifthStrict.CornerKernel.rawCheck f19938 t19938 c19938.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19938 : StrictCut c19938 := physical c19938 f19938 t19938 check19938
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19790
  · exact area19812
  · exact area19851
  · exact area19860
  · exact area19869
  · exact area19870
  · exact area19873
  · exact area19886
  · exact area19892
  · exact area19894
  · exact area19897
  · exact area19900
  · exact area19907
  · exact area19908
  · exact area19909
  · exact area19923
  · exact area19931
  · exact area19938
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0310
