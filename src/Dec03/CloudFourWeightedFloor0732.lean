import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0732
def c20411 : Cut := ⟨20411,[(66026219018932111,70742377520284405),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20411 : AnnotatedLeaf := [⟨⟨1042740111060896,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨4555570230321629,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨9617940686832019,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26356289566125223,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24753724351266063,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5731329092322104,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t20411 : CornerProof.Search := .done
theorem check20411 : FifthStrict.CornerKernel.rawCheck f20411 t20411 c20411.box = true := by decide +kernel
theorem area20411 : StrictCut c20411 := physical c20411 f20411 t20411 check20411
def c20446 : Cut := ⟨20446,[(60131020892241743,61310060517579817),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(2719696793371278,3399620991714097),(-4305441243766195,-3767261088295421),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f20446 : AnnotatedLeaf := [⟨⟨13656858674820786,[0, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5333148622168155,[0, 2, 1, 11, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14151622255891500,[0, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨534645657890974,[0, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5070135738061751,[0, 9, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33311183089094766,[0, 9, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t20446 : CornerProof.Search := .done
theorem check20446 : FifthStrict.CornerKernel.rawCheck f20446 t20446 c20446.box = true := by decide +kernel
theorem area20446 : StrictCut c20446 := physical c20446 f20446 t20446 check20446
def c20462 : Cut := ⟨20462,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(0,7074237752028440),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20462 : AnnotatedLeaf := [⟨⟨3664726590743962,[0, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7212463786457270,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11723811046338724,[6, 2, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24145527272820515,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨11625446089408677,[0, 9, 6, 2, 1, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨13685619252158785,[0, 9, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t20462 : CornerProof.Search := .done
theorem check20462 : FifthStrict.CornerKernel.rawCheck f20462 t20462 c20462.box = true := by decide +kernel
theorem area20462 : StrictCut c20462 := physical c20462 f20462 t20462 check20462
def c20467 : Cut := ⟨20467,[(56593902016227524,61310060517579817),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(10878787173485113,14958332363542030),(-5381801554707744,-4843621399236970),(0,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20467 : AnnotatedLeaf := [⟨⟨5924947204908617,[0, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17326648999854084,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8073140810594475,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13901803145043854,[2, 10, 1, 5, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3376381214048547,[0, 9, 2, 10, 1, 3, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23454672663478356,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t20467 : CornerProof.Search := .done
theorem check20467 : FifthStrict.CornerKernel.rawCheck f20467 t20467 c20467.box = true := by decide +kernel
theorem area20467 : StrictCut c20467 := physical c20467 f20467 t20467 check20467
def c20499 : Cut := ⟨20499,[(56593902016227524,61310060517579817),(313035020527258482,314803579965265592),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-5381801554707744,-4843621399236970),(1359848396685639,5439393586742556),(-8610882487532389,-8072702332061615),(0,4079545190056917),(-2152720621883098,0)]⟩
def f20499 : AnnotatedLeaf := [⟨⟨5039068832038375,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4879662157816542,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14555218511574220,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13662528828494895,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16003625439130893,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17917490268873007,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t20499 : CornerProof.Search := .done
theorem check20499 : FifthStrict.CornerKernel.rawCheck f20499 t20499 c20499.box = true := by decide +kernel
theorem area20499 : StrictCut c20499 := physical c20499 f20499 t20499 check20499
def c20521 : Cut := ⟨20521,[(60720540704910780,61310060517579817),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-5919981710178518),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20521 : AnnotatedLeaf := [⟨⟨14539775344192793,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5232503335950332,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6099954630545090,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨20566648370231083,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19208815964882640,[0, 9, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6409896392125994,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t20521 : CornerProof.Search := .done
theorem check20521 : FifthStrict.CornerKernel.rawCheck f20521 t20521 c20521.box = true := by decide +kernel
theorem area20521 : StrictCut c20521 := physical c20521 f20521 t20521 check20521
def c20532 : Cut := ⟨20532,[(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-8072702332061615),(0,2719696793371278),(-2152720621883098,0)]⟩
def f20532 : AnnotatedLeaf := [⟨⟨5039068832038375,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4879662157816542,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14555218511574220,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13662528828494895,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨16003625439130893,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩,⟨⟨17917490268873007,[2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t20532 : CornerProof.Search := .done
theorem check20532 : FifthStrict.CornerKernel.rawCheck f20532 t20532 c20532.box = true := by decide +kernel
theorem area20532 : StrictCut c20532 := physical c20532 f20532 t20532 check20532
def c20612 : Cut := ⟨20612,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-20397725950284588,-19037877553598949),(-8610882487532389,-7534522176590841),(-18357953355256130,-17678029156913310),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f20612 : AnnotatedLeaf := [⟨⟨5825181802713496,[2, 1, 11, 12, 4, 9, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨1487006523358128,[4, 6, 2, 10, 1, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28653621060273563,[4, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9214931858807519,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10852248361600944,[2, 7, 10, 1, 3, 4, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨16024604431174284,[4, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t20612 : CornerProof.Search := .done
theorem check20612 : FifthStrict.CornerKernel.rawCheck f20612 t20612 c20612.box = true := by decide +kernel
theorem area20612 : StrictCut c20612 := physical c20612 f20612 t20612 check20612
def c20757 : Cut := ⟨20757,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f20757 : AnnotatedLeaf := [⟨⟨9685856905081948,[0, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6524672675746288,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨14679954515629561,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14380118399566749,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨4616554152806442,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22170437389096945,[0, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t20757 : CornerProof.Search := .done
theorem check20757 : FifthStrict.CornerKernel.rawCheck f20757 t20757 c20757.box = true := by decide +kernel
theorem area20757 : StrictCut c20757 := physical c20757 f20757 t20757 check20757
def c20852 : Cut := ⟨20852,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,7074237752028440),(3399620991714097,4079545190056917),(-7534522176590841,-5381801554707744),(-2039772595028460,-1359848396685640),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-3229080932824647,0)]⟩
def f20852 : AnnotatedLeaf := [⟨⟨1667985945866210,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨24899724518844082,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12281190599734125,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨18763487010067212,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨14067290111273688,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨377915852142618,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t20852 : CornerProof.Search := .done
theorem check20852 : FifthStrict.CornerKernel.rawCheck f20852 t20852 c20852.box = true := by decide +kernel
theorem area20852 : StrictCut c20852 := physical c20852 f20852 t20852 check20852
def c20853 : Cut := ⟨20853,[(66026219018932111,68384298269608258),(340447691816368688,341331971535372243),(0,7074237752028440),(3399620991714097,3739583090885507),(-7534522176590841,-6458161865649292),(-1699810495857050,-1359848396685640),(-8072702332061615,-7534522176590841),(-2719696793371279,0),(-3229080932824647,0)]⟩
def f20853 : AnnotatedLeaf := [⟨⟨5995287588498080,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2712634644752403,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3259096523621144,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨2384988476431568,[0, 9, 6, 2, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17594664753593310,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40110922051031428,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t20853 : CornerProof.Search := .done
theorem check20853 : FifthStrict.CornerKernel.rawCheck f20853 t20853 c20853.box = true := by decide +kernel
theorem area20853 : StrictCut c20853 := physical c20853 f20853 t20853 check20853
def c20942 : Cut := ⟨20942,[(70742377520284405,75458536021636699),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,5439393586742556),(-9687242798473938,-9149062643003164),(5439393586742556,6799241983428195),(-11839963420357035,-10763603109415486),(1359848396685639,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f20942 : AnnotatedLeaf := [⟨⟨6492185155710991,[0, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨6230312654824819,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12839695812301204,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10827527058411194,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10999770144492537,[0, 9, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨24668103212187188,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t20942 : CornerProof.Search := .done
theorem check20942 : FifthStrict.CornerKernel.rawCheck f20942 t20942 c20942.box = true := by decide +kernel
theorem area20942 : StrictCut c20942 := physical c20942 f20942 t20942 check20942
def c21007 : Cut := ⟨21007,[(56593902016227524,58951981266903670),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f21007 : AnnotatedLeaf := [⟨⟨1129364867180166,[2, 10, 11, 7, 12, 0]⟩,.terminal⟩,⟨⟨10166394371548762,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15267052337320171,[0, 9, 8, 2, 1, 3, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3611727506141398,[0, 5, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨29367639946400533,[0, 9, 2, 10, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨12515415009336902,[0, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t21007 : CornerProof.Search := .done
theorem check21007 : FifthStrict.CornerKernel.rawCheck f21007 t21007 c21007.box = true := by decide +kernel
theorem area21007 : StrictCut c21007 := physical c21007 f21007 t21007 check21007
def c21042 : Cut := ⟨21042,[(70742377520284405,73100456770960552),(83122293586334172,84890853024341283),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(-8610882487532389,-7534522176590841),(5439393586742556,8159090380113834),(-13992684042240132,-12916323731298583),(0,8159090380113834),(-4305441243766195,0)]⟩
def f21042 : AnnotatedLeaf := [⟨⟨19148380179899119,[0, 9, 8, 5, 1, 3, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9132136530336435,[0, 9, 5, 1, 3, 7, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨20004495085569454,[0, 8, 5, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨2303363147114878,[5, 10, 1, 3, 7, 0, 2]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4237256457177428,[5, 10, 1, 3, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨17231962637830618,[0, 5, 11, 7]⟩,.terminal⟩]
def t21042 : CornerProof.Search := .done
theorem check21042 : FifthStrict.CornerKernel.rawCheck f21042 t21042 c21042.box = true := by decide +kernel
theorem area21042 : StrictCut c21042 := physical c21042 f21042 t21042 check21042
def c21120 : Cut := ⟨21120,[(56593902016227524,58951981266903670),(88427971900355503,90196531338362613),(0,7074237752028440),(13598483966856391,16318180760227669),(-7534522176590841,-6458161865649292),(1359848396685639,5439393586742556),(-8610882487532389,-7534522176590841),(0,5439393586742556),(-2152720621883098,0)]⟩
def f21120 : AnnotatedLeaf := [⟨⟨8786980366664384,[2, 5, 10, 3, 1, 7, 12, 0]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩,⟨⟨1211115866070223,[2, 5, 10, 11, 7, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨15293921044136898,[2, 10, 11, 7, 12, 0, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨9448912954711836,[0, 9, 2, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨29059757764340061,[0, 9, 2, 1, 4, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8256906042004530,[2, 5, 10, 11, 4, 12, 0, 8]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t21120 : CornerProof.Search := .done
theorem check21120 : FifthStrict.CornerKernel.rawCheck f21120 t21120 c21120.box = true := by decide +kernel
theorem area21120 : StrictCut c21120 := physical c21120 f21120 t21120 check21120
def c21161 : Cut := ⟨21161,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,17848010206499012),(-6996342021120067,-6458161865649292),(6119317785085375,6799241983428195),(-10763603109415486,-9687242798473938),(3739583090885507,4079545190056917),(-2152720621883098,-1614540466412324)]⟩
def f21161 : AnnotatedLeaf := [⟨⟨24005355220405603,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7004546714950006,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7359629893064692,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8363476701570834,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18901067060003499,[0, 9, 8, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6423518447933300,[0, 9, 8, 5, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t21161 : CornerProof.Search := .done
theorem check21161 : FifthStrict.CornerKernel.rawCheck f21161 t21161 c21161.box = true := by decide +kernel
theorem area21161 : StrictCut c21161 := physical c21161 f21161 t21161 check21161
def c21163 : Cut := ⟨21163,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-10763603109415486,-9687242798473938),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21163 : AnnotatedLeaf := [⟨⟨24005355220405603,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7004546714950006,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7359629893064692,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8363476701570834,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18901067060003499,[0, 9, 8, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6423518447933300,[0, 9, 8, 5, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t21163 : CornerProof.Search := .done
theorem check21163 : FifthStrict.CornerKernel.rawCheck f21163 t21163 c21163.box = true := by decide +kernel
theorem area21163 : StrictCut c21163 := physical c21163 f21163 t21163 check21163
def c21164 : Cut := ⟨21164,[(63668139768255964,66026219018932111),(86659412462348393,88427971900355503),(5305678314021330,7074237752028440),(17678029156913308,18357953355256127),(-6996342021120067,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(3399620991714097,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f21164 : AnnotatedLeaf := [⟨⟨24005355220405603,[0, 9, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7004546714950006,[0, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7359629893064692,[0, 9, 8, 5, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8363476701570834,[0, 9, 5, 3, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨18901067060003499,[0, 9, 8, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6423518447933300,[0, 9, 8, 5, 3, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t21164 : CornerProof.Search := .done
theorem check21164 : FifthStrict.CornerKernel.rawCheck f21164 t21164 c21164.box = true := by decide +kernel
theorem area21164 : StrictCut c21164 := physical c21164 f21164 t21164 check21164
def cuts : List Cut := [c20411,c20446,c20462,c20467,c20499,c20521,c20532,c20612,c20757,c20852,c20853,c20942,c21007,c21042,c21120,c21161,c21163,c21164]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area20411
  · exact area20446
  · exact area20462
  · exact area20467
  · exact area20499
  · exact area20521
  · exact area20532
  · exact area20612
  · exact area20757
  · exact area20852
  · exact area20853
  · exact area20942
  · exact area21007
  · exact area21042
  · exact area21120
  · exact area21161
  · exact area21163
  · exact area21164
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0732
