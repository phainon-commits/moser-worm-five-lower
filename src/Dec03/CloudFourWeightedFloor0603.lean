import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0603
def c4616 : Cut := ⟨4616,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13938446066027803,-13598483966856393),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8814505719068526),(-2719696793371279,-1359848396685640),(-2152720621883098,-228354838961835)]⟩
def f4616 : AnnotatedLeaf := [⟨⟨11190755327534796,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨7989196291551337,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3104055239457262,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨5631719623053708,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44141867556330830,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4616 : CornerProof.Search := .done
def c4654 : Cut := ⟨4654,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f4654 : AnnotatedLeaf := [⟨⟨14910151089317367,[0, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7480134617820486,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨6866463323955877,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34069158251127606,[0, 9, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8731686755706598,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4654 : CornerProof.Search := .done
def c4684 : Cut := ⟨4684,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4684 : AnnotatedLeaf := [⟨⟨20499345115748433,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨6351594802611094,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18753401935803962,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3747745726354382,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22705506457410063,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t4684 : CornerProof.Search := .done
def c4685 : Cut := ⟨4685,[(71067360526655314,71355590902807024),(344604553604916212,344869090411386463),(3537118876014220,3597886077638097),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4685 : AnnotatedLeaf := [⟨⟨20499345115748433,[2, 7, 1, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨6351594802611094,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18753401935803962,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨3747745726354382,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22705506457410063,[0, 6, 2, 7, 10, 1, 8, 12]⟩,.terminal⟩]
def t4685 : CornerProof.Search := .done
def c4746 : Cut := ⟨4746,[(16506554754733027,18864634005409174),(254672559073023850,268821034577080730),(0,14148475504056880),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388),(0,2719696793371278),(0,4305441243766194)]⟩
def f4746 : AnnotatedLeaf := [⟨⟨9548001091203649,[0, 9, 7, 3, 1, 11, 4, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1807471505722208,[0, 2, 3, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨332774723794070,[0, 7, 1, 11, 4]⟩,.terminal⟩,⟨⟨31389133950464548,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28980212766743459,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4746 : CornerProof.Search := .done
def c4767 : Cut := ⟨4767,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f4767 : AnnotatedLeaf := [⟨⟨1617688158292681,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3374510883761317,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17553996240151838,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2412427431780459,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨47098971323941638,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4767 : CornerProof.Search := .done
def c4769 : Cut := ⟨4769,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4769 : AnnotatedLeaf := [⟨⟨2189485559282752,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1873288622078604,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14853031899214630,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48043797846841541,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5097990110510406,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t4769 : CornerProof.Search := .done
def c4780 : Cut := ⟨4780,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f4780 : AnnotatedLeaf := [⟨⟨20569069649505946,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨2128356580244586,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8187375363674324,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2184006876292860,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38988785568210217,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t4780 : CornerProof.Search := .done
def c4781 : Cut := ⟨4781,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f4781 : AnnotatedLeaf := [⟨⟨20569069649505946,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨2128356580244586,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8187375363674324,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2184006876292860,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨38988785568210217,[6, 2, 7, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t4781 : CornerProof.Search := .done
def c4798 : Cut := ⟨4798,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4798 : AnnotatedLeaf := [⟨⟨3207812770448568,[9, 8, 5, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨26732898482573960,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨16433533566749000,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨4119925288858327,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21563423929298078,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4798 : CornerProof.Search := .done
def c4799 : Cut := ⟨4799,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f4799 : AnnotatedLeaf := [⟨⟨3207812770448568,[9, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨26732898482573960,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16433533566749000,[0, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨4119925288858327,[9, 8, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨21563423929298078,[0, 8, 3, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t4799 : CornerProof.Search := .done
def c4802 : Cut := ⟨4802,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4802 : AnnotatedLeaf := [⟨⟨24166652181491832,[2, 5, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17127385019257809,[8, 5, 1, 6, 4, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨18729864629695251,[8, 3, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨496708199855779,[8, 3, 1, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11536984007627262,[4, 7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4802 : CornerProof.Search := .done
def c4813 : Cut := ⟨4813,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f4813 : AnnotatedLeaf := [⟨⟨24166652181491832,[2, 5, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17127385019257809,[8, 5, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨18729864629695251,[8, 3, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 5 true (.side 3 true) (.cut 0 3 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨496708199855779,[8, 3, 1, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨11536984007627262,[4, 7, 0, 9, 8, 10, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4813 : CornerProof.Search := .done
def c4814 : Cut := ⟨4814,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4814 : AnnotatedLeaf := [⟨⟨22078086525250,[0, 9, 8, 5, 3, 1, 11, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩,⟨⟨5244732446407291,[0, 9, 8, 5, 3, 1, 4, 7]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨15703445535987090,[0, 9, 8, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13317902432254211,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨37769435536754091,[0, 9, 8, 5, 1, 6, 4, 7]⟩,(.rotate 2 .terminal)⟩]
def t4814 : CornerProof.Search := .done
def c4824 : Cut := ⟨4824,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4824 : AnnotatedLeaf := [⟨⟨2552567421118592,[0, 7, 2, 3, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24960429439002039,[0, 7, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨20404502230803619,[0, 7, 8, 3, 1, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨1829608391266331,[0, 8, 10, 3, 1, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22310486555737353,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t4824 : CornerProof.Search := .done
def c4826 : Cut := ⟨4826,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4826 : AnnotatedLeaf := [⟨⟨4770068105719595,[0, 7, 8, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨4372347296291162,[0, 7, 8, 10, 3, 1, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14053789314329858,[8, 3, 6, 12, 0, 9, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31067688378779137,[0, 9, 8, 10, 3, 11, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17793700942808182,[0, 7, 8, 10, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t4826 : CornerProof.Search := .done
def c4827 : Cut := ⟨4827,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4827 : AnnotatedLeaf := [⟨⟨4485222779163003,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12054920590859397,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7864298295333841,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12139902579079156,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35513249793492536,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4827 : CornerProof.Search := .done
def c4829 : Cut := ⟨4829,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4829 : AnnotatedLeaf := [⟨⟨4485222779163003,[0, 8, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12054920590859397,[0, 2, 10, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7864298295333841,[0, 8, 10, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12139902579079156,[0, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨35513249793492536,[0, 9, 8, 10, 11, 6, 12]⟩,(.rotate 3 .terminal)⟩]
def t4829 : CornerProof.Search := .done
def cuts : List Cut := [c4616,c4654,c4684,c4685,c4746,c4767,c4769,c4780,c4781,c4798,c4799,c4802,c4813,c4814,c4824,c4826,c4827,c4829]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4616,t4616,c4616.box),(f4654,t4654,c4654.box),(f4684,t4684,c4684.box),(f4685,t4685,c4685.box),(f4746,t4746,c4746.box),(f4767,t4767,c4767.box),(f4769,t4769,c4769.box),(f4780,t4780,c4780.box),(f4781,t4781,c4781.box),(f4798,t4798,c4798.box),(f4799,t4799,c4799.box),(f4802,t4802,c4802.box),(f4813,t4813,c4813.box),(f4814,t4814,c4814.box),(f4824,t4824,c4824.box),(f4826,t4826,c4826.box),(f4827,t4827,c4827.box),(f4829,t4829,c4829.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4616 : FifthStrict.CornerKernel.rawCheck f4616 t4616 c4616.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4616 : StrictCut c4616 := physical c4616 f4616 t4616 check4616
theorem check4654 : FifthStrict.CornerKernel.rawCheck f4654 t4654 c4654.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4654 : StrictCut c4654 := physical c4654 f4654 t4654 check4654
theorem check4684 : FifthStrict.CornerKernel.rawCheck f4684 t4684 c4684.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4684 : StrictCut c4684 := physical c4684 f4684 t4684 check4684
theorem check4685 : FifthStrict.CornerKernel.rawCheck f4685 t4685 c4685.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4685 : StrictCut c4685 := physical c4685 f4685 t4685 check4685
theorem check4746 : FifthStrict.CornerKernel.rawCheck f4746 t4746 c4746.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4746 : StrictCut c4746 := physical c4746 f4746 t4746 check4746
theorem check4767 : FifthStrict.CornerKernel.rawCheck f4767 t4767 c4767.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4767 : StrictCut c4767 := physical c4767 f4767 t4767 check4767
theorem check4769 : FifthStrict.CornerKernel.rawCheck f4769 t4769 c4769.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4769 : StrictCut c4769 := physical c4769 f4769 t4769 check4769
theorem check4780 : FifthStrict.CornerKernel.rawCheck f4780 t4780 c4780.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4780 : StrictCut c4780 := physical c4780 f4780 t4780 check4780
theorem check4781 : FifthStrict.CornerKernel.rawCheck f4781 t4781 c4781.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4781 : StrictCut c4781 := physical c4781 f4781 t4781 check4781
theorem check4798 : FifthStrict.CornerKernel.rawCheck f4798 t4798 c4798.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4798 : StrictCut c4798 := physical c4798 f4798 t4798 check4798
theorem check4799 : FifthStrict.CornerKernel.rawCheck f4799 t4799 c4799.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4799 : StrictCut c4799 := physical c4799 f4799 t4799 check4799
theorem check4802 : FifthStrict.CornerKernel.rawCheck f4802 t4802 c4802.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4802 : StrictCut c4802 := physical c4802 f4802 t4802 check4802
theorem check4813 : FifthStrict.CornerKernel.rawCheck f4813 t4813 c4813.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4813 : StrictCut c4813 := physical c4813 f4813 t4813 check4813
theorem check4814 : FifthStrict.CornerKernel.rawCheck f4814 t4814 c4814.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4814 : StrictCut c4814 := physical c4814 f4814 t4814 check4814
theorem check4824 : FifthStrict.CornerKernel.rawCheck f4824 t4824 c4824.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4824 : StrictCut c4824 := physical c4824 f4824 t4824 check4824
theorem check4826 : FifthStrict.CornerKernel.rawCheck f4826 t4826 c4826.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4826 : StrictCut c4826 := physical c4826 f4826 t4826 check4826
theorem check4827 : FifthStrict.CornerKernel.rawCheck f4827 t4827 c4827.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4827 : StrictCut c4827 := physical c4827 f4827 t4827 check4827
theorem check4829 : FifthStrict.CornerKernel.rawCheck f4829 t4829 c4829.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4829 : StrictCut c4829 := physical c4829 f4829 t4829 check4829
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4616
  · exact area4654
  · exact area4684
  · exact area4685
  · exact area4746
  · exact area4767
  · exact area4769
  · exact area4780
  · exact area4781
  · exact area4798
  · exact area4799
  · exact area4802
  · exact area4813
  · exact area4814
  · exact area4824
  · exact area4826
  · exact area4827
  · exact area4829
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0603
