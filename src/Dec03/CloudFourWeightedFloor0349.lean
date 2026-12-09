import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0349
def c30079 : Cut := ⟨30079,[(4716158501352293,9432317002704587),(436834181187756186,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(8610882487532388,9149062643003162),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6119317785085377,-5439393586742557),(1614540466412322,2152720621883097)]⟩
def f30079 : AnnotatedLeaf := [⟨⟨31994350046913207,[8, 2, 6, 1, 11, 7]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22213844257397484,[4, 12, 2, 6, 10, 1, 7]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17849399733617243,[8, 2, 6, 10, 1]⟩,.terminal⟩]
def t30079 : CornerProof.Search := .done
def c30086 : Cut := ⟨30086,[(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(0,28296951008113761),(-27196967933712784,-21757574346970227),(4305441243766194,6458161865649291),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f30086 : AnnotatedLeaf := [⟨⟨5702244912283895,[6, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27884723629735695,[4, 0, 6, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨38470625495908345,[4, 0, 2, 10, 1, 11, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t30086 : CornerProof.Search := .done
def c30098 : Cut := ⟨30098,[(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(5305678314021330,7074237752028440),(-10878787173485114,-5439393586742557),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-5543749556156104),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f30098 : AnnotatedLeaf := [⟨⟨23239030922377959,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20410703991345179,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 3 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28407859124204796,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30098 : CornerProof.Search := .done
def c30102 : Cut := ⟨30102,[(68384298269608258,69563337894946331),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30102 : AnnotatedLeaf := [⟨⟨13529394713347262,[2, 7, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨20801853076139759,[0, 9, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨37726346248440914,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t30102 : CornerProof.Search := .done
def c30105 : Cut := ⟨30105,[(70742377520284405,71921417145622478),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8078728508651006,-6458161865649292),(-8159090380113836,-6799241983428197),(-7534522176590841,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f30105 : AnnotatedLeaf := [⟨⟨26035554035338556,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨13059478188532608,[0, 6, 2, 7, 1, 11, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨32962561814056770,[2, 7, 1, 3, 5, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 2 true) .terminal .terminal))⟩]
def t30105 : CornerProof.Search := .done
def c30113 : Cut := ⟨30113,[(70742377520284405,75458536021636699),(339563412097365133,346637649849393573),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,2152720621883097)]⟩
def f30113 : AnnotatedLeaf := [⟨⟨21688376790897257,[9, 6, 2, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15185762523428374,[2, 7, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35183454723602303,[4, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30113 : CornerProof.Search := .done
def c30115 : Cut := ⟨30115,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,3537118876014220),(-24477271140341506,-23117422743655867),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(0,2152720621883097)]⟩
def f30115 : AnnotatedLeaf := [⟨⟨21688376790897257,[9, 6, 2, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15185762523428374,[2, 7, 1, 8, 4, 9]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨35183454723602303,[4, 6, 2, 7, 1, 3, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t30115 : CornerProof.Search := .done
def c30119 : Cut := ⟨30119,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,5305678314021330),(-5439393586742557,-2719696793371279),(-8610882487532389,-8072702332061615),(-8159090380113836,-6799241983428197),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2152720621883098,-1076360310941549)]⟩
def f30119 : AnnotatedLeaf := [⟨⟨16728029926868566,[6, 2, 7, 10, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨41747908055950687,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨13581656055108682,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30119 : CornerProof.Search := .done
def c30120 : Cut := ⟨30120,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(3537118876014220,10611356628042660),(-5439393586742557,-4759469388399738),(-8610882487532389,-8072702332061615),(-8159090380113836,-7479166181771017),(-10225422953944712,-9687242798473938),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f30120 : AnnotatedLeaf := [⟨⟨11578996383618546,[0, 9, 6, 2, 10, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨24045696496266852,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨36432901158042537,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t30120 : CornerProof.Search := .done
def c30128 : Cut := ⟨30128,[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(10763603109415485,11839963420357033),(-19037877553598949,-16318180760227671),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(1076360310941548,2152720621883097)]⟩
def f30128 : AnnotatedLeaf := [⟨⟨19491565136028669,[4, 2, 6, 10, 1]⟩,.terminal⟩,⟨⟨37391329957344287,[8, 9, 6, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15174698944554979,[2, 10, 1, 11, 7, 8, 12, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩]
def t30128 : CornerProof.Search := .done
def c30144 : Cut := ⟨30144,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f30144 : AnnotatedLeaf := [⟨⟨34163876445280988,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27721356481857480,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10172361110789467,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30144 : CornerProof.Search := .done
def c30145 : Cut := ⟨30145,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(1359848396685639,2719696793371278),(-1076360310941549,0)]⟩
def f30145 : AnnotatedLeaf := [⟨⟨34163876445280988,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨27721356481857480,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10172361110789467,[2, 7, 10, 1, 11, 4, 0, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t30145 : CornerProof.Search := .done
def c30155 : Cut := ⟨30155,[(66026219018932111,70742377520284405),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30155 : AnnotatedLeaf := [⟨⟨14655136453770972,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨3327030765955440,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨54075426818201523,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30155 : CornerProof.Search := .done
def c30168 : Cut := ⟨30168,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,0),(-9687242798473938,-9149062643003164),(-5439393586742557,-2719696793371279),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f30168 : AnnotatedLeaf := [⟨⟨12247528305937364,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨25136055532105439,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34674010199885132,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t30168 : CornerProof.Search := .done
def c30170 : Cut := ⟨30170,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f30170 : AnnotatedLeaf := [⟨⟨5321531213960133,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨54513503339055709,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12222559484912093,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩]
def t30170 : CornerProof.Search := .done
def c30171 : Cut := ⟨30171,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(5305678314021330,7074237752028440),(-4419507289228328,-4079545190056918),(-9687242798473938,-9149062643003164),(-2719696793371279,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f30171 : AnnotatedLeaf := [⟨⟨5321531213960133,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨54513503339055709,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨12222559484912093,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩]
def t30171 : CornerProof.Search := .done
def c30177 : Cut := ⟨30177,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f30177 : AnnotatedLeaf := [⟨⟨6330455849060534,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨40826307106451403,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24900831082415998,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t30177 : CornerProof.Search := .done
def c30191 : Cut := ⟨30191,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-2719696793371279,-1359848396685640),(-10763603109415486,-9687242798473938),(0,679924198342819),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-1076360310941549)]⟩
def f30191 : AnnotatedLeaf := [⟨⟨11630593030866211,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨32215975603499004,[0, 9, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩,⟨⟨28211025403562719,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t30191 : CornerProof.Search := .done
def cuts : List Cut := [c30079,c30086,c30098,c30102,c30105,c30113,c30115,c30119,c30120,c30128,c30144,c30145,c30155,c30168,c30170,c30171,c30177,c30191]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30079,t30079,c30079.box),(f30086,t30086,c30086.box),(f30098,t30098,c30098.box),(f30102,t30102,c30102.box),(f30105,t30105,c30105.box),(f30113,t30113,c30113.box),(f30115,t30115,c30115.box),(f30119,t30119,c30119.box),(f30120,t30120,c30120.box),(f30128,t30128,c30128.box),(f30144,t30144,c30144.box),(f30145,t30145,c30145.box),(f30155,t30155,c30155.box),(f30168,t30168,c30168.box),(f30170,t30170,c30170.box),(f30171,t30171,c30171.box),(f30177,t30177,c30177.box),(f30191,t30191,c30191.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30079 : FifthStrict.CornerKernel.rawCheck f30079 t30079 c30079.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30079 : StrictCut c30079 := physical c30079 f30079 t30079 check30079
theorem check30086 : FifthStrict.CornerKernel.rawCheck f30086 t30086 c30086.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30086 : StrictCut c30086 := physical c30086 f30086 t30086 check30086
theorem check30098 : FifthStrict.CornerKernel.rawCheck f30098 t30098 c30098.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30098 : StrictCut c30098 := physical c30098 f30098 t30098 check30098
theorem check30102 : FifthStrict.CornerKernel.rawCheck f30102 t30102 c30102.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30102 : StrictCut c30102 := physical c30102 f30102 t30102 check30102
theorem check30105 : FifthStrict.CornerKernel.rawCheck f30105 t30105 c30105.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30105 : StrictCut c30105 := physical c30105 f30105 t30105 check30105
theorem check30113 : FifthStrict.CornerKernel.rawCheck f30113 t30113 c30113.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30113 : StrictCut c30113 := physical c30113 f30113 t30113 check30113
theorem check30115 : FifthStrict.CornerKernel.rawCheck f30115 t30115 c30115.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30115 : StrictCut c30115 := physical c30115 f30115 t30115 check30115
theorem check30119 : FifthStrict.CornerKernel.rawCheck f30119 t30119 c30119.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30119 : StrictCut c30119 := physical c30119 f30119 t30119 check30119
theorem check30120 : FifthStrict.CornerKernel.rawCheck f30120 t30120 c30120.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30120 : StrictCut c30120 := physical c30120 f30120 t30120 check30120
theorem check30128 : FifthStrict.CornerKernel.rawCheck f30128 t30128 c30128.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30128 : StrictCut c30128 := physical c30128 f30128 t30128 check30128
theorem check30144 : FifthStrict.CornerKernel.rawCheck f30144 t30144 c30144.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30144 : StrictCut c30144 := physical c30144 f30144 t30144 check30144
theorem check30145 : FifthStrict.CornerKernel.rawCheck f30145 t30145 c30145.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30145 : StrictCut c30145 := physical c30145 f30145 t30145 check30145
theorem check30155 : FifthStrict.CornerKernel.rawCheck f30155 t30155 c30155.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30155 : StrictCut c30155 := physical c30155 f30155 t30155 check30155
theorem check30168 : FifthStrict.CornerKernel.rawCheck f30168 t30168 c30168.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30168 : StrictCut c30168 := physical c30168 f30168 t30168 check30168
theorem check30170 : FifthStrict.CornerKernel.rawCheck f30170 t30170 c30170.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30170 : StrictCut c30170 := physical c30170 f30170 t30170 check30170
theorem check30171 : FifthStrict.CornerKernel.rawCheck f30171 t30171 c30171.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30171 : StrictCut c30171 := physical c30171 f30171 t30171 check30171
theorem check30177 : FifthStrict.CornerKernel.rawCheck f30177 t30177 c30177.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30177 : StrictCut c30177 := physical c30177 f30177 t30177 check30177
theorem check30191 : FifthStrict.CornerKernel.rawCheck f30191 t30191 c30191.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30191 : StrictCut c30191 := physical c30191 f30191 t30191 check30191
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30079
  · exact area30086
  · exact area30098
  · exact area30102
  · exact area30105
  · exact area30113
  · exact area30115
  · exact area30119
  · exact area30120
  · exact area30128
  · exact area30144
  · exact area30145
  · exact area30155
  · exact area30168
  · exact area30170
  · exact area30171
  · exact area30177
  · exact area30191
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0349
