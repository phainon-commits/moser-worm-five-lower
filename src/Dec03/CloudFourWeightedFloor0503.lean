import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0503
def c19192 : Cut := ⟨19192,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19192 : AnnotatedLeaf := [⟨⟨29298837007080156,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29804907433956501,[8, 10, 1, 3, 6, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5197365242851271,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7756484354040006,[8, 2, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩]
def t19192 : CornerProof.Search := .done
def c19193 : Cut := ⟨19193,[(61310060517579817,63668139768255964),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19193 : AnnotatedLeaf := [⟨⟨29298837007080156,[0, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29804907433956501,[8, 10, 1, 3, 6, 12, 0, 9, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨5197365242851271,[0, 8, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7756484354040006,[8, 2, 10, 1, 3, 6, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩]
def t19193 : CornerProof.Search := .done
def c19194 : Cut := ⟨19194,[(61310060517579817,63668139768255964),(208690013684838987,210458573122846097),(5305678314021330,6189958033024885),(15638256561884849,16318180760227669),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f19194 : AnnotatedLeaf := [⟨⟨2562023464574028,[0, 9, 7, 8, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22245739326419274,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩,⟨⟨36836150838979213,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨10413680407955419,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19194 : CornerProof.Search := .done
def c19199 : Cut := ⟨19199,[(61310060517579817,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19199 : AnnotatedLeaf := [⟨⟨14850315241011491,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15390255690907077,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28142804027419947,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13674219078589420,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19199 : CornerProof.Search := .done
def c19200 : Cut := ⟨19200,[(62489100142917890,63668139768255964),(210016433263344319,210458573122846097),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-7265432098855454,-6996342021120067),(5439393586742556,8159090380113834),(-8610882487532389,-8341792409797002),(1359848396685639,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f19200 : AnnotatedLeaf := [⟨⟨23739184700207850,[2, 8, 1, 6, 12, 0, 9]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨4413135785626707,[2, 8, 10, 1, 6, 12, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14014161816949452,[0, 9, 7, 2, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29891111735143925,[0, 9, 7, 2, 10, 1, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t19200 : CornerProof.Search := .done
def c19205 : Cut := ⟨19205,[(63668139768255964,66026219018932111),(206921454246831877,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7491051991835580,-6458161865649292),(5439393586742556,6799241983428195),(-8879972565267777,-8610882487532389),(2379734694199868,2719696793371278),(-2152720621883098,-1614540466412324)]⟩
def f19205 : AnnotatedLeaf := [⟨⟨11110264988572552,[0, 2, 10, 1, 6, 12]⟩,.terminal⟩,⟨⟨13490455510105106,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18050672374378270,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨29406201164872005,[0, 9, 7, 8, 10, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19205 : CornerProof.Search := .done
def c19219 : Cut := ⟨19219,[(66026219018932111,75458536021636699),(205152894808824767,212227132560853208),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f19219 : AnnotatedLeaf := [⟨⟨27857293709470783,[0, 9, 2, 8, 10, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4433768252700369,[0, 9, 2, 8, 1, 3, 6, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34176887164460476,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨5589644911296306,[0, 9, 7, 8, 1, 3, 6]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩]
def t19219 : CornerProof.Search := .done
def c19224 : Cut := ⟨19224,[(70742377520284405,75458536021636699),(205152894808824767,208690013684838987),(0,7074237752028440),(10198862975142293,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f19224 : AnnotatedLeaf := [⟨⟨24433780995632695,[0, 7, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨23674457164923430,[0, 9, 2, 1, 11, 3, 6, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨10557320736486565,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13392035140885244,[0, 9, 8, 10, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t19224 : CornerProof.Search := .done
def c19228 : Cut := ⟨19228,[(4716158501352293,7074237752028440),(120262041784483484,134410517288540364),(3537118876014220,7074237752028440),(8159090380113834,9518938776799473),(4305441243766194,8610882487532388),(2719696793371278,8159090380113834),(6458161865649291,8610882487532388),(2719696793371278,4079545190056917),(0,1076360310941548)]⟩
def f19228 : AnnotatedLeaf := [⟨⟨26740449784874064,[0, 9, 2, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1918798757321078,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39810099033860836,[0, 8, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩,⟨⟨3588246461871956,[0, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t19228 : CornerProof.Search := .done
def c19231 : Cut := ⟨19231,[(11790396253380733,14148475504056880),(130873398412526144,141484755040568805),(7074237752028440,8842797190035550),(9518938776799473,10878787173485113),(4305441243766194,5381801554707742),(1359848396685639,5439393586742556),(4305441243766194,8610882487532388),(0,1359848396685639),(1076360310941548,2152720621883097)]⟩
def f19231 : AnnotatedLeaf := [⟨⟨5851470502688759,[0, 9, 8, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 8 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18464353796770916,[0, 9, 8, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22715549291111824,[2, 3, 1, 11, 6, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25026220447356435,[0, 9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩]
def t19231 : CornerProof.Search := .done
def c19238 : Cut := ⟨19238,[(58951981266903670,61310060517579817),(325414936593308252,328952055469322472),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,-538180155470775),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-538180155470775,0)]⟩
def f19238 : AnnotatedLeaf := [⟨⟨4825429450815777,[2, 7, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨8172968672725539,[4, 0, 9, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34404266631829414,[2, 7, 10, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24654929282557204,[2, 7, 10, 1, 11, 3, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t19238 : CornerProof.Search := .done
def c19243 : Cut := ⟨19243,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f19243 : AnnotatedLeaf := [⟨⟨23259813701592784,[0, 6, 2, 7, 1, 11, 3, 8, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨23250224853438969,[0, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1860646261319838,[4, 0, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23686909221576343,[2, 1, 8, 4, 5, 12, 9, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩]
def t19243 : CornerProof.Search := .done
def c19247 : Cut := ⟨19247,[(61310060517579817,66026219018932111),(212227132560853208,215764251436867428),(0,7074237752028440),(10878787173485113,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f19247 : AnnotatedLeaf := [⟨⟨36581782992396903,[0, 9, 2, 10, 1, 3, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨17026207510317273,[0, 9, 7, 8, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11231529993003041,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7218073542210717,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t19247 : CornerProof.Search := .done
def c19275 : Cut := ⟨19275,[(58951981266903670,61310060517579817),(325414936593308252,339563412097365133),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-9518938776799475,-5439393586742557),(-4305441243766195,0),(-2719696793371279,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f19275 : AnnotatedLeaf := [⟨⟨1734690379575074,[4, 0, 9, 2, 1, 11, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15948417288479636,[2, 10, 1, 11, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13244825439433429,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41129660930439795,[2, 10, 1, 3, 4, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t19275 : CornerProof.Search := .done
def c19283 : Cut := ⟨19283,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19283 : AnnotatedLeaf := [⟨⟨12973372462047722,[2, 7, 10, 1, 11, 4, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨46532199554322348,[2, 7, 10, 1, 11, 3, 4, 12, 0, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6503964345054742,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨6048057676503122,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t19283 : CornerProof.Search := .done
def c19284 : Cut := ⟨19284,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-1359848396685640,0),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(-679924198342820,0),(-1076360310941549,0)]⟩
def f19284 : AnnotatedLeaf := [⟨⟨31273322305419310,[0, 2, 10, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨1936516134427936,[0, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩,⟨⟨9906374409514106,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28941381188566583,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t19284 : CornerProof.Search := .done
def c19320 : Cut := ⟨19320,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f19320 : AnnotatedLeaf := [⟨⟨9977919097597672,[5, 12, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨19341161481721123,[5, 12, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18067154684323318,[4, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨24671358774285821,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t19320 : CornerProof.Search := .done
def c19322 : Cut := ⟨19322,[(0,4716158501352293),(314803579965265592,316572139403272702),(0,7074237752028440),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-2719696793371279,0),(4305441243766194,6458161865649291)]⟩
def f19322 : AnnotatedLeaf := [⟨⟨8844784743584043,[2, 7, 10, 1, 11, 8, 5, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨28761887710668850,[5, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17525027628671683,[2, 7, 10, 1, 11, 5, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16925893955003359,[2, 7, 10, 1, 11, 4, 12, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t19322 : CornerProof.Search := .done
def cuts : List Cut := [c19192,c19193,c19194,c19199,c19200,c19205,c19219,c19224,c19228,c19231,c19238,c19243,c19247,c19275,c19283,c19284,c19320,c19322]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f19192,t19192,c19192.box),(f19193,t19193,c19193.box),(f19194,t19194,c19194.box),(f19199,t19199,c19199.box),(f19200,t19200,c19200.box),(f19205,t19205,c19205.box),(f19219,t19219,c19219.box),(f19224,t19224,c19224.box),(f19228,t19228,c19228.box),(f19231,t19231,c19231.box),(f19238,t19238,c19238.box),(f19243,t19243,c19243.box),(f19247,t19247,c19247.box),(f19275,t19275,c19275.box),(f19283,t19283,c19283.box),(f19284,t19284,c19284.box),(f19320,t19320,c19320.box),(f19322,t19322,c19322.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check19192 : FifthStrict.CornerKernel.rawCheck f19192 t19192 c19192.box = true := check_of_batch batchCheckOK 0 rfl
theorem area19192 : StrictCut c19192 := physical c19192 f19192 t19192 check19192
theorem check19193 : FifthStrict.CornerKernel.rawCheck f19193 t19193 c19193.box = true := check_of_batch batchCheckOK 1 rfl
theorem area19193 : StrictCut c19193 := physical c19193 f19193 t19193 check19193
theorem check19194 : FifthStrict.CornerKernel.rawCheck f19194 t19194 c19194.box = true := check_of_batch batchCheckOK 2 rfl
theorem area19194 : StrictCut c19194 := physical c19194 f19194 t19194 check19194
theorem check19199 : FifthStrict.CornerKernel.rawCheck f19199 t19199 c19199.box = true := check_of_batch batchCheckOK 3 rfl
theorem area19199 : StrictCut c19199 := physical c19199 f19199 t19199 check19199
theorem check19200 : FifthStrict.CornerKernel.rawCheck f19200 t19200 c19200.box = true := check_of_batch batchCheckOK 4 rfl
theorem area19200 : StrictCut c19200 := physical c19200 f19200 t19200 check19200
theorem check19205 : FifthStrict.CornerKernel.rawCheck f19205 t19205 c19205.box = true := check_of_batch batchCheckOK 5 rfl
theorem area19205 : StrictCut c19205 := physical c19205 f19205 t19205 check19205
theorem check19219 : FifthStrict.CornerKernel.rawCheck f19219 t19219 c19219.box = true := check_of_batch batchCheckOK 6 rfl
theorem area19219 : StrictCut c19219 := physical c19219 f19219 t19219 check19219
theorem check19224 : FifthStrict.CornerKernel.rawCheck f19224 t19224 c19224.box = true := check_of_batch batchCheckOK 7 rfl
theorem area19224 : StrictCut c19224 := physical c19224 f19224 t19224 check19224
theorem check19228 : FifthStrict.CornerKernel.rawCheck f19228 t19228 c19228.box = true := check_of_batch batchCheckOK 8 rfl
theorem area19228 : StrictCut c19228 := physical c19228 f19228 t19228 check19228
theorem check19231 : FifthStrict.CornerKernel.rawCheck f19231 t19231 c19231.box = true := check_of_batch batchCheckOK 9 rfl
theorem area19231 : StrictCut c19231 := physical c19231 f19231 t19231 check19231
theorem check19238 : FifthStrict.CornerKernel.rawCheck f19238 t19238 c19238.box = true := check_of_batch batchCheckOK 10 rfl
theorem area19238 : StrictCut c19238 := physical c19238 f19238 t19238 check19238
theorem check19243 : FifthStrict.CornerKernel.rawCheck f19243 t19243 c19243.box = true := check_of_batch batchCheckOK 11 rfl
theorem area19243 : StrictCut c19243 := physical c19243 f19243 t19243 check19243
theorem check19247 : FifthStrict.CornerKernel.rawCheck f19247 t19247 c19247.box = true := check_of_batch batchCheckOK 12 rfl
theorem area19247 : StrictCut c19247 := physical c19247 f19247 t19247 check19247
theorem check19275 : FifthStrict.CornerKernel.rawCheck f19275 t19275 c19275.box = true := check_of_batch batchCheckOK 13 rfl
theorem area19275 : StrictCut c19275 := physical c19275 f19275 t19275 check19275
theorem check19283 : FifthStrict.CornerKernel.rawCheck f19283 t19283 c19283.box = true := check_of_batch batchCheckOK 14 rfl
theorem area19283 : StrictCut c19283 := physical c19283 f19283 t19283 check19283
theorem check19284 : FifthStrict.CornerKernel.rawCheck f19284 t19284 c19284.box = true := check_of_batch batchCheckOK 15 rfl
theorem area19284 : StrictCut c19284 := physical c19284 f19284 t19284 check19284
theorem check19320 : FifthStrict.CornerKernel.rawCheck f19320 t19320 c19320.box = true := check_of_batch batchCheckOK 16 rfl
theorem area19320 : StrictCut c19320 := physical c19320 f19320 t19320 check19320
theorem check19322 : FifthStrict.CornerKernel.rawCheck f19322 t19322 c19322.box = true := check_of_batch batchCheckOK 17 rfl
theorem area19322 : StrictCut c19322 := physical c19322 f19322 t19322 check19322
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area19192
  · exact area19193
  · exact area19194
  · exact area19199
  · exact area19200
  · exact area19205
  · exact area19219
  · exact area19224
  · exact area19228
  · exact area19231
  · exact area19238
  · exact area19243
  · exact area19247
  · exact area19275
  · exact area19283
  · exact area19284
  · exact area19320
  · exact area19322
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0503
