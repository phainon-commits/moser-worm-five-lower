import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0594
def c35152 : Cut := ⟨35152,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(0,3537118876014220),(0,679924198342819),(-8610882487532389,-6458161865649292),(-4079545190056918,-3399620991714099),(-8610882487532389,-7534522176590841),(0,169981049585704),(-2152720621883098,-1076360310941549)]⟩
def f35152 : AnnotatedLeaf := [⟨⟨27995901319461538,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨6563732005522378,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨5596851967736791,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31901108745207227,[0, 6, 2, 10, 1, 4, 12]⟩,.terminal⟩]
def t35152 : CornerProof.Search := .done
theorem check35152 : FifthStrict.CornerKernel.rawCheck f35152 t35152 c35152.box = true := by decide +kernel
theorem area35152 : StrictCut c35152 := physical c35152 f35152 t35152 check35152
def c35160 : Cut := ⟨35160,[(66026219018932111,68384298269608258),(346637649849393573,350174768725407793),(6189958033024885,7074237752028440),(10878787173485113,12238635570170752),(-12403045239175436,-11839963420357035),(8159090380113834,10002148175362550),(-12535979970960367,-10763603109415486),(5439393586742556,6119317785085375),(-4305441243766195,-3229080932824647)]⟩
def f35160 : AnnotatedLeaf := [⟨⟨71998002407658,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28493747452842364,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11878313336595147,[0, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31613535246082765,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35160 : CornerProof.Search := .done
theorem check35160 : FifthStrict.CornerKernel.rawCheck f35160 t35160 c35160.box = true := by decide +kernel
theorem area35160 : StrictCut c35160 := physical c35160 f35160 t35160 check35160
def c35169 : Cut := ⟨35169,[(67205258644270184,68384298269608258),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-7534522176590841,-6996342021120067),(-1359848396685640,-679924198342820),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-2152720621883098,0)]⟩
def f35169 : AnnotatedLeaf := [⟨⟨17516470896478771,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20907882604082720,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨5452393286562550,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28180847250803892,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal)))⟩]
def t35169 : CornerProof.Search := .done
theorem check35169 : FifthStrict.CornerKernel.rawCheck f35169 t35169 c35169.box = true := by decide +kernel
theorem area35169 : StrictCut c35169 := physical c35169 f35169 t35169 check35169
def c35172 : Cut := ⟨35172,[(67205258644270184,68384298269608258),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-12481742940503959,-10763603109415486),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(5439393586742556,6119317785085375),(-4843621399236970,-4305441243766195)]⟩
def f35172 : AnnotatedLeaf := [⟨⟨71998002407658,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28493747452842364,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11878313336595147,[0, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31613535246082765,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35172 : CornerProof.Search := .done
theorem check35172 : FifthStrict.CornerKernel.rawCheck f35172 t35172 c35172.box = true := by decide +kernel
theorem area35172 : StrictCut c35172 := physical c35172 f35172 t35172 check35172
def c35176 : Cut := ⟨35176,[(67794778456939221,68384298269608258),(339563412097365133,343100530973379353),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(6119317785085375,6459279884256785),(-3229080932824647,-2152720621883098)]⟩
def f35176 : AnnotatedLeaf := [⟨⟨71998002407658,[0, 6, 2, 7, 10, 11, 1, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28493747452842364,[0, 6, 2, 7, 10, 11, 1, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11878313336595147,[0, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31613535246082765,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t35176 : CornerProof.Search := .done
theorem check35176 : FifthStrict.CornerKernel.rawCheck f35176 t35176 c35176.box = true := by decide +kernel
theorem area35176 : StrictCut c35176 := physical c35176 f35176 t35176 check35176
def c35182 : Cut := ⟨35182,[(68384298269608258,69563337894946331),(343100530973379353,344869090411386463),(5305678314021330,7074237752028440),(4079545190056917,5439393586742556),(-8610882487532389,-8072702332061615),(4079545190056917,5439393586742556),(-10225422953944712,-9687242798473938),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f35182 : AnnotatedLeaf := [⟨⟨7807950986178438,[2, 7, 1, 11, 4, 12, 0, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨8795278951539356,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨12499367435372101,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨42954996664838039,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t35182 : CornerProof.Search := .done
theorem check35182 : FifthStrict.CornerKernel.rawCheck f35182 t35182 c35182.box = true := by decide +kernel
theorem area35182 : StrictCut c35182 := physical c35182 f35182 t35182 check35182
def c35188 : Cut := ⟨35188,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(0,1768559438007110),(0,679924198342819),(-8610882487532389,-6458161865649292),(-3399620991714099,-2719696793371279),(-8610882487532389,-7534522176590841),(0,339962099171409),(-2152720621883098,0)]⟩
def f35188 : AnnotatedLeaf := [⟨⟨27995901319461538,[0, 6, 2, 10, 1, 5, 12]⟩,.terminal⟩,⟨⟨6563732005522378,[0, 6, 2, 10, 1, 8, 4, 12]⟩,.terminal⟩,⟨⟨5596851967736791,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31901108745207227,[0, 6, 2, 10, 1, 4, 12]⟩,.terminal⟩]
def t35188 : CornerProof.Search := .done
theorem check35188 : FifthStrict.CornerKernel.rawCheck f35188 t35188 c35188.box = true := by decide +kernel
theorem area35188 : StrictCut c35188 := physical c35188 f35188 t35188 check35188
def c35189 : Cut := ⟨35189,[(68384298269608258,70742377520284405),(341774111394874020,342216251254375798),(5305678314021330,7074237752028440),(1359848396685639,2719696793371278),(-7669067215458535,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f35189 : AnnotatedLeaf := [⟨⟨34041488639420200,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9314216919155836,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22294017842367092,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨6407870636984806,[2, 7, 1, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t35189 : CornerProof.Search := .done
theorem check35189 : FifthStrict.CornerKernel.rawCheck f35189 t35189 c35189.box = true := by decide +kernel
theorem area35189 : StrictCut c35189 := physical c35189 f35189 t35189 check35189
def c35197 : Cut := ⟨35197,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,8842797190035550),(12918559768513571,13598483966856391),(-8879972565267777,-8610882487532389),(10878787173485113,11218749272656522),(-9687242798473938,-9418152720738551),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35197 : AnnotatedLeaf := [⟨⟨5704410110276201,[0, 9, 2, 7, 10, 11, 8, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨21915509410864531,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨19110036623839318,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨25327637892947884,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t35197 : CornerProof.Search := .done
theorem check35197 : FifthStrict.CornerKernel.rawCheck f35197 t35197 c35197.box = true := by decide +kernel
theorem area35197 : StrictCut c35197 := physical c35197 f35197 t35197 check35197
def c35203 : Cut := ⟨35203,[(69268577988611812,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-8879972565267777,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f35203 : AnnotatedLeaf := [⟨⟨2997241748903105,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨18494663022263120,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30984222914683500,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19581466352078209,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35203 : CornerProof.Search := .done
theorem check35203 : FifthStrict.CornerKernel.rawCheck f35203 t35203 c35203.box = true := by decide +kernel
theorem area35203 : StrictCut c35203 := physical c35203 f35203 t35203 check35203
def c35208 : Cut := ⟨35208,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-9687242798473938,-9418152720738551),(5439393586742556,6799241983428195),(-11032693187150874,-10763603109415486),(1359848396685639,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f35208 : AnnotatedLeaf := [⟨⟨18107209122948399,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11365387638452410,[0, 9, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8034112752265730,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34550884524261396,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t35208 : CornerProof.Search := .done
theorem check35208 : FifthStrict.CornerKernel.rawCheck f35208 t35208 c35208.box = true := by decide +kernel
theorem area35208 : StrictCut c35208 := physical c35208 f35208 t35208 check35208
def c35232 : Cut := ⟨35232,[(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-11785417983398144,-10763603109415486),(-3399620991714099,-2719696793371279),(-12378143575827809,-11839963420357035),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f35232 : AnnotatedLeaf := [⟨⟨5464852039119314,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9121428555689617,[0, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25020884078114768,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32450429365004235,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35232 : CornerProof.Search := .done
theorem check35232 : FifthStrict.CornerKernel.rawCheck f35232 t35232 c35232.box = true := by decide +kernel
theorem area35232 : StrictCut c35232 := physical c35232 f35232 t35232 check35232
def c35248 : Cut := ⟨35248,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(-679924198342820,-339962099171410),(-11301783264886261,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35248 : AnnotatedLeaf := [⟨⟨38045447865306179,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22806743531435524,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6711850864350020,[6, 2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4493551776836211,[6, 2, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t35248 : CornerProof.Search := .done
theorem check35248 : FifthStrict.CornerKernel.rawCheck f35248 t35248 c35248.box = true := by decide +kernel
theorem area35248 : StrictCut c35248 := physical c35248 f35248 t35248 check35248
def c35250 : Cut := ⟨35250,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(7074237752028440,8842797190035550),(2719696793371278,3059658892542687),(-10225422953944712,-9687242798473938),(-1699810495857050,-1359848396685640),(-11570873342621648,-11301783264886261),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35250 : AnnotatedLeaf := [⟨⟨38045447865306179,[0, 9, 6, 2, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22806743531435524,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨6711850864350020,[6, 2, 10, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4493551776836211,[6, 2, 10, 1, 11, 5, 12, 0]⟩,.terminal⟩]
def t35250 : CornerProof.Search := .done
theorem check35250 : FifthStrict.CornerKernel.rawCheck f35250 t35250 c35250.box = true := by decide +kernel
theorem area35250 : StrictCut c35250 := physical c35250 f35250 t35250 check35250
def c35258 : Cut := ⟨35258,[(73100456770960552,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(5439393586742556,6799241983428195),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f35258 : AnnotatedLeaf := [⟨⟨370668371013961,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4390271262520126,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17435928503226406,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨49860725901167440,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t35258 : CornerProof.Search := .done
theorem check35258 : FifthStrict.CornerKernel.rawCheck f35258 t35258 c35258.box = true := by decide +kernel
theorem area35258 : StrictCut c35258 := physical c35258 f35258 t35258 check35258
def c35261 : Cut := ⟨35261,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(6189958033024885,7074237752028440),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f35261 : AnnotatedLeaf := [⟨⟨20679265979653128,[0, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13285013197892493,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16310428388225933,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21782886472156380,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t35261 : CornerProof.Search := .done
theorem check35261 : FifthStrict.CornerKernel.rawCheck f35261 t35261 c35261.box = true := by decide +kernel
theorem area35261 : StrictCut c35261 := physical c35261 f35261 t35261 check35261
def c35262 : Cut := ⟨35262,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,8842797190035550),(10878787173485113,11218749272656522),(-9687242798473938,-8610882487532389),(4419507289228326,4759469388399736),(-10763603109415486,-9687242798473938),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098)]⟩
def f35262 : AnnotatedLeaf := [⟨⟨13267823845549732,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨25514394794292708,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨7996330289580665,[0, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25279045108504829,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t35262 : CornerProof.Search := .done
theorem check35262 : FifthStrict.CornerKernel.rawCheck f35262 t35262 c35262.box = true := by decide +kernel
theorem area35262 : StrictCut c35262 := physical c35262 f35262 t35262 check35262
def c35263 : Cut := ⟨35263,[(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(1359848396685639,2039772595028458),(-11252946951102995,-10763603109415486),(-3399620991714099,-2719696793371279),(-12791983308754556,-11839963420357035),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f35263 : AnnotatedLeaf := [⟨⟨5464852039119314,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨9121428555689617,[0, 9, 6, 2, 10, 1]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨25020884078114768,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32450429365004235,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35263 : CornerProof.Search := .done
theorem check35263 : FifthStrict.CornerKernel.rawCheck f35263 t35263 c35263.box = true := by decide +kernel
theorem area35263 : StrictCut c35263 := physical c35263 f35263 t35263 check35263
def cuts : List Cut := [c35152,c35160,c35169,c35172,c35176,c35182,c35188,c35189,c35197,c35203,c35208,c35232,c35248,c35250,c35258,c35261,c35262,c35263]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35152
  · exact area35160
  · exact area35169
  · exact area35172
  · exact area35176
  · exact area35182
  · exact area35188
  · exact area35189
  · exact area35197
  · exact area35203
  · exact area35208
  · exact area35232
  · exact area35248
  · exact area35250
  · exact area35258
  · exact area35261
  · exact area35262
  · exact area35263
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0594
