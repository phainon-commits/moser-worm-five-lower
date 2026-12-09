import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0400
def c35099 : Cut := ⟨35099,[(73100456770960552,73689976583629588),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-9518938776799475,-8839014578456656),(-8610882487532389,-8072702332061615),(-11218749272656524,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f35099 : AnnotatedLeaf := [⟨⟨10780773137038030,[6, 2, 1, 11, 3, 12, 0]⟩,.terminal⟩,⟨⟨10001836958613899,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51274983942276005,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 4 true (.side 5 true) .terminal .terminal) .terminal))⟩]
def t35099 : CornerProof.Search := .done
def c35100 : Cut := ⟨35100,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-10198862975142295,-9858900875970885),(-7534522176590841,-7265432098855454),(-11218749272656524,-10878787173485114),(-8879972565267777,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f35100 : AnnotatedLeaf := [⟨⟨10780773137038030,[6, 2, 1, 11, 3, 12, 0]⟩,.terminal⟩,⟨⟨10001836958613899,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨51274983942276005,[0, 9, 6, 2, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t35100 : CornerProof.Search := .done
def c35101 : Cut := ⟨35101,[(73100456770960552,74279496396298625),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(-2719696793371279,-2039772595028460),(-8610882487532389,-7534522176590841),(-6119317785085377,-5439393586742557),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f35101 : AnnotatedLeaf := [⟨⟨21301670417063086,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨24917892663359516,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25838030957505332,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t35101 : CornerProof.Search := .done
def c35103 : Cut := ⟨35103,[(73100456770960552,74279496396298625),(346637649849393573,348406209287400683),(5305678314021330,7074237752028440),(-10878787173485114,-10198862975142295),(-9821787837341632,-9687242798473938),(-11218749272656524,-10878787173485114),(-10763603109415486,-10629058070547793),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f35103 : AnnotatedLeaf := [⟨⟨26973132114703441,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16965894439416399,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28118567483808094,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t35103 : CornerProof.Search := .done
def c35104 : Cut := ⟨35104,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-21757574346970227,-20397725950284588),(-8610882487532389,-7534522176590841),(-17678029156913310,-16318180760227671),(-8610882487532389,-8072702332061615),(-4419507289228328,-4079545190056918),(-1076360310941549,0)]⟩
def f35104 : AnnotatedLeaf := [⟨⟨5462288008288375,[4, 6, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨20857880284604564,[2, 1, 11, 8, 12, 4, 6]⟩,.terminal⟩,⟨⟨45737425745034995,[2, 7, 10, 1, 8, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t35104 : CornerProof.Search := .done
def c35105 : Cut := ⟨35105,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(6632097892526662,7074237752028440),(-1359848396685640,0),(-9956332876209325,-9687242798473938),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35105 : AnnotatedLeaf := [⟨⟨10651062045837574,[0, 9, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14131132477005656,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨47275399515084704,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t35105 : CornerProof.Search := .done
def c35108 : Cut := ⟨35108,[(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,0)]⟩
def f35108 : AnnotatedLeaf := [⟨⟨14216222335443689,[0, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨24899233133210612,[0, 6, 2, 7, 10, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32942138569273633,[0, 2, 10, 11, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t35108 : CornerProof.Search := .done
def c35111 : Cut := ⟨35111,[(74279496396298625,75458536021636699),(345311230270888240,345753370130390018),(5305678314021330,7074237752028440),(-339962099171410,0),(-9418152720738551,-9283607681870858),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35111 : AnnotatedLeaf := [⟨⟨13833388913173869,[6, 2, 7, 1, 11, 5, 12, 0, 9]⟩,(.rotate 2 .terminal)⟩,⟨⟨16834338313520602,[6, 2, 7, 10, 1, 11, 3, 5, 12, 0]⟩,.terminal⟩,⟨⟨41389866811233464,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 7 .terminal)⟩]
def t35111 : CornerProof.Search := .done
def c35113 : Cut := ⟨35113,[(74279496396298625,75458536021636699),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-10763603109415486,-8610882487532389),(5439393586742556,6119317785085375),(-2152720621883098,0)]⟩
def f35113 : AnnotatedLeaf := [⟨⟨14664126719491114,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19344027356351199,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨38049439962085621,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35113 : CornerProof.Search := .done
def c35116 : Cut := ⟨35116,[(75311156068469439,75458536021636699),(348406209287400683,348516744252276127),(6189958033024885,7074237752028440),(-17338067057741901,-16998104958570491),(-8341792409797002,-8274519890363156),(-13598483966856393,-12918559768513574),(-10223486766392913,-9687242798473938),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]⟩
def f35116 : AnnotatedLeaf := [⟨⟨19969280683478307,[2, 7, 1, 11, 3, 12, 4, 0, 9, 6]⟩,.terminal⟩,⟨⟨10674074791415091,[4, 0, 9, 6, 2, 7, 10, 1, 11, 3]⟩,.terminal⟩,⟨⟨41414238563034536,[4, 0, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t35116 : CornerProof.Search := .done
def c35120 : Cut := ⟨35120,[(56593902016227524,61310060517579817),(339563412097365133,343100530973379353),(0,7074237752028440),(8159090380113834,10878787173485113),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f35120 : AnnotatedLeaf := [⟨⟨44121701634262837,[0, 9, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17636937557308443,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10298954846356655,[0, 9, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 5 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t35120 : CornerProof.Search := .done
def c35121 : Cut := ⟨35121,[(60131020892241743,61310060517579817),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(6799241983428195,8159090380113834),(-4305441243766195,-3767261088295421),(0,2719696793371278),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f35121 : AnnotatedLeaf := [⟨⟨35644157473099586,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3381615618418269,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33031820946410080,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35121 : CornerProof.Search := .done
def c35122 : Cut := ⟨35122,[(60131020892241743,61310060517579817),(339563412097365133,341331971535372243),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-4305441243766195,0)]⟩
def f35122 : AnnotatedLeaf := [⟨⟨36212276369759339,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9018682992426539,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26826634675742057,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35122 : CornerProof.Search := .done
def c35124 : Cut := ⟨35124,[(61310060517579817,66026219018932111),(339563412097365133,343100530973379353),(0,7074237752028440),(0,679924198342819),(-6458161865649292,-4305441243766195),(-4419507289228328,-4079545190056918),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-2152720621883098,0)]⟩
def f35124 : AnnotatedLeaf := [⟨⟨36212276369759339,[0, 6, 2, 10, 1, 11, 8, 4, 5]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9018682992426539,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨26826634675742057,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35124 : CornerProof.Search := .done
def c35130 : Cut := ⟨35130,[(63078619955586927,63668139768255964),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-339962099171410,0),(-2421810699618486,-2152720621883098)]⟩
def f35130 : AnnotatedLeaf := [⟨⟨27585739694364863,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨24022905279779104,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨20448949063783967,[0, 9, 6, 2, 7, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35130 : CornerProof.Search := .done
def c35136 : Cut := ⟨35136,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7516377611530217),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-4305441243766195,-2152720621883098)]⟩
def f35136 : AnnotatedLeaf := [⟨⟨23211681246388082,[0, 9, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨8725459826660216,[0, 9, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨40120452964879637,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35136 : CornerProof.Search := .done
def c35137 : Cut := ⟨35137,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7516377611530217),(4079545190056917,5439393586742556),(-6458161865649292,-4305441243766195),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-679924198342820,0),(-4305441243766195,-2152720621883098)]⟩
def f35137 : AnnotatedLeaf := [⟨⟨23211681246388082,[0, 9, 2, 7, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨8725459826660216,[0, 9, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨40120452964879637,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t35137 : CornerProof.Search := .done
def c35138 : Cut := ⟨35138,[(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(13598483966856391,14958332363542030),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,6119317785085375),(-4305441243766195,-2152720621883098)]⟩
def f35138 : AnnotatedLeaf := [⟨⟨26495797751926264,[0, 9, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16195453635156557,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨29366342650845114,[0, 2, 7, 10, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t35138 : CornerProof.Search := .done
def cuts : List Cut := [c35099,c35100,c35101,c35103,c35104,c35105,c35108,c35111,c35113,c35116,c35120,c35121,c35122,c35124,c35130,c35136,c35137,c35138]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35099,t35099,c35099.box),(f35100,t35100,c35100.box),(f35101,t35101,c35101.box),(f35103,t35103,c35103.box),(f35104,t35104,c35104.box),(f35105,t35105,c35105.box),(f35108,t35108,c35108.box),(f35111,t35111,c35111.box),(f35113,t35113,c35113.box),(f35116,t35116,c35116.box),(f35120,t35120,c35120.box),(f35121,t35121,c35121.box),(f35122,t35122,c35122.box),(f35124,t35124,c35124.box),(f35130,t35130,c35130.box),(f35136,t35136,c35136.box),(f35137,t35137,c35137.box),(f35138,t35138,c35138.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35099 : FifthStrict.CornerKernel.rawCheck f35099 t35099 c35099.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35099 : StrictCut c35099 := physical c35099 f35099 t35099 check35099
theorem check35100 : FifthStrict.CornerKernel.rawCheck f35100 t35100 c35100.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35100 : StrictCut c35100 := physical c35100 f35100 t35100 check35100
theorem check35101 : FifthStrict.CornerKernel.rawCheck f35101 t35101 c35101.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35101 : StrictCut c35101 := physical c35101 f35101 t35101 check35101
theorem check35103 : FifthStrict.CornerKernel.rawCheck f35103 t35103 c35103.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35103 : StrictCut c35103 := physical c35103 f35103 t35103 check35103
theorem check35104 : FifthStrict.CornerKernel.rawCheck f35104 t35104 c35104.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35104 : StrictCut c35104 := physical c35104 f35104 t35104 check35104
theorem check35105 : FifthStrict.CornerKernel.rawCheck f35105 t35105 c35105.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35105 : StrictCut c35105 := physical c35105 f35105 t35105 check35105
theorem check35108 : FifthStrict.CornerKernel.rawCheck f35108 t35108 c35108.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35108 : StrictCut c35108 := physical c35108 f35108 t35108 check35108
theorem check35111 : FifthStrict.CornerKernel.rawCheck f35111 t35111 c35111.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35111 : StrictCut c35111 := physical c35111 f35111 t35111 check35111
theorem check35113 : FifthStrict.CornerKernel.rawCheck f35113 t35113 c35113.box = true := check_of_batch batchCheckOK 8 rfl
theorem area35113 : StrictCut c35113 := physical c35113 f35113 t35113 check35113
theorem check35116 : FifthStrict.CornerKernel.rawCheck f35116 t35116 c35116.box = true := check_of_batch batchCheckOK 9 rfl
theorem area35116 : StrictCut c35116 := physical c35116 f35116 t35116 check35116
theorem check35120 : FifthStrict.CornerKernel.rawCheck f35120 t35120 c35120.box = true := check_of_batch batchCheckOK 10 rfl
theorem area35120 : StrictCut c35120 := physical c35120 f35120 t35120 check35120
theorem check35121 : FifthStrict.CornerKernel.rawCheck f35121 t35121 c35121.box = true := check_of_batch batchCheckOK 11 rfl
theorem area35121 : StrictCut c35121 := physical c35121 f35121 t35121 check35121
theorem check35122 : FifthStrict.CornerKernel.rawCheck f35122 t35122 c35122.box = true := check_of_batch batchCheckOK 12 rfl
theorem area35122 : StrictCut c35122 := physical c35122 f35122 t35122 check35122
theorem check35124 : FifthStrict.CornerKernel.rawCheck f35124 t35124 c35124.box = true := check_of_batch batchCheckOK 13 rfl
theorem area35124 : StrictCut c35124 := physical c35124 f35124 t35124 check35124
theorem check35130 : FifthStrict.CornerKernel.rawCheck f35130 t35130 c35130.box = true := check_of_batch batchCheckOK 14 rfl
theorem area35130 : StrictCut c35130 := physical c35130 f35130 t35130 check35130
theorem check35136 : FifthStrict.CornerKernel.rawCheck f35136 t35136 c35136.box = true := check_of_batch batchCheckOK 15 rfl
theorem area35136 : StrictCut c35136 := physical c35136 f35136 t35136 check35136
theorem check35137 : FifthStrict.CornerKernel.rawCheck f35137 t35137 c35137.box = true := check_of_batch batchCheckOK 16 rfl
theorem area35137 : StrictCut c35137 := physical c35137 f35137 t35137 check35137
theorem check35138 : FifthStrict.CornerKernel.rawCheck f35138 t35138 c35138.box = true := check_of_batch batchCheckOK 17 rfl
theorem area35138 : StrictCut c35138 := physical c35138 f35138 t35138 check35138
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35099
  · exact area35100
  · exact area35101
  · exact area35103
  · exact area35104
  · exact area35105
  · exact area35108
  · exact area35111
  · exact area35113
  · exact area35116
  · exact area35120
  · exact area35121
  · exact area35122
  · exact area35124
  · exact area35130
  · exact area35136
  · exact area35137
  · exact area35138
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0400
