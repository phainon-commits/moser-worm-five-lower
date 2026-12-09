import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0401
def c35139 : Cut := ⟨35139,[(64847179393594037,66026219018932111),(340447691816368688,341331971535372243),(5305678314021330,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-6189071787913905),(-1359848396685640,0),(-7669067215458535,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f35139 : AnnotatedLeaf := [⟨⟨11680521365856528,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨56378751630676373,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3998321041395033,[2, 10, 1, 11, 4, 5, 0, 6]⟩,(.cut 2 6 true (.side 11 true) .terminal .terminal)⟩]
def t35139 : CornerProof.Search := .done
def c35140 : Cut := ⟨35140,[(64847179393594037,66026219018932111),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-6458161865649292,-6189071787913905),(-1359848396685640,0),(-7669067215458535,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f35140 : AnnotatedLeaf := [⟨⟨24003474084855648,[6, 2, 7, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨17760343104627422,[0, 9, 6, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨30293776848444864,[0, 9, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35140 : CornerProof.Search := .done
def c35144 : Cut := ⟨35144,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(1326419578505332,1768559438007110),(9518938776799473,10878787173485113),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(-4305441243766195,-2152720621883098)]⟩
def f35144 : AnnotatedLeaf := [⟨⟨26306591541881449,[2, 7, 10, 1, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9619787172299028,[2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36131215323747457,[2, 7, 10, 1, 3, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t35144 : CornerProof.Search := .done
def c35146 : Cut := ⟨35146,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(7074237752028440,7958517471031995),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(5439393586742556,5779355685913965),(-4305441243766195,-2152720621883098)]⟩
def f35146 : AnnotatedLeaf := [⟨⟨26988298725038950,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨7078267614431111,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨37991027698457873,[2, 7, 10, 11, 5, 0]⟩,(.rotate 3 .terminal)⟩]
def t35146 : CornerProof.Search := .done
def c35147 : Cut := ⟨35147,[(65436699206263074,66026219018932111),(341331971535372243,341774111394874020),(5305678314021330,7074237752028440),(1359848396685639,1529829446271343),(-6458161865649292,-5381801554707744),(-2889677842956984,-2719696793371279),(-7534522176590841,-6996342021120067),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f35147 : AnnotatedLeaf := [⟨⟨9373089702867080,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨41047782895140814,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨21636721439920040,[0, 9, 6, 2, 7, 10, 1, 11, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35147 : CornerProof.Search := .done
def c35154 : Cut := ⟨35154,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(0,3537118876014220),(0,2719696793371278),(-7803612254326228,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(1359848396685639,2039772595028458),(0,269090077735387)]⟩
def f35154 : AnnotatedLeaf := [⟨⟨1529893473947246,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15580932494027864,[0, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨54946768069952824,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t35154 : CornerProof.Search := .done
def c35163 : Cut := ⟨35163,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(0,2719696793371278),(-2152720621883098,0)]⟩
def f35163 : AnnotatedLeaf := [⟨⟨31854413622830798,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15388328093599224,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨24814852321497912,[0, 9, 6, 2, 7, 1, 11, 3, 8, 4, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 1 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t35163 : CornerProof.Search := .done
def c35164 : Cut := ⟨35164,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-5919981710178518,-5381801554707744),(9518938776799473,10878787173485113),(-6458161865649292,-5919981710178518),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f35164 : AnnotatedLeaf := [⟨⟨16927076220874633,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨12590456664974544,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨42540061152078757,[0, 9, 6, 2, 7, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t35164 : CornerProof.Search := .done
def c35181 : Cut := ⟨35181,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-9118353137576079,-8610882487532389),(14278408165199210,14618370264370620),(-10225422953944712,-9956332876209325),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35181 : AnnotatedLeaf := [⟨⟨20104925521479930,[0, 2, 7, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨3138653627419688,[0, 2, 7, 10, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48814014889028317,[0, 9, 2, 7, 10, 3, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩]
def t35181 : CornerProof.Search := .done
def c35185 : Cut := ⟨35185,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-6458161865649292,-4305441243766195),(4759469388399736,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,3059658892542687),(-2152720621883098,-1076360310941549)]⟩
def f35185 : AnnotatedLeaf := [⟨⟨6101798079973363,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨40502497644725118,[0, 6, 2, 7, 10, 1, 3, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨25453298313229454,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t35185 : CornerProof.Search := .done
def c35191 : Cut := ⟨35191,[(68384298269608258,70742377520284405),(342879461043628464,343100530973379353),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-9687242798473938,-8610882487532389),(13598483966856391,13768465016442095),(-10494513031680099,-10225422953944712),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647)]⟩
def f35191 : AnnotatedLeaf := [⟨⟨11185733572939454,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨13336071970763657,[0, 9, 6, 2, 7, 10, 3, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨47535788494224824,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35191 : CornerProof.Search := .done
def c35192 : Cut := ⟨35192,[(68384298269608258,70742377520284405),(343100530973379353,343542670832881130),(6189958033024885,7074237752028440),(2039772595028458,2719696793371278),(-8610882487532389,-7534522176590841),(-1359848396685640,-679924198342820),(-9687242798473938,-9418152720738551),(679924198342819,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35192 : AnnotatedLeaf := [⟨⟨8066660150619685,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨19634637054623406,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨44356296832684843,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35192 : CornerProof.Search := .done
def c35194 : Cut := ⟨35194,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-7534522176590841,-7265432098855454),(-2039772595028460,-1359848396685640),(-9418152720738551,-9149062643003164),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35194 : AnnotatedLeaf := [⟨⟨31175672736282871,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14459362528010980,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26422558773634084,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t35194 : CornerProof.Search := .done
def c35198 : Cut := ⟨35198,[(68384298269608258,70742377520284405),(344869090411386463,346637649849393573),(7074237752028440,10611356628042660),(14958332363542030,16318180760227669),(-10225422953944712,-9687242798473938),(12238635570170752,13598483966856391),(-10763603109415486,-9687242798473938),(4079545190056917,5439393586742556),(-3229080932824647,-2152720621883098)]⟩
def f35198 : AnnotatedLeaf := [⟨⟨16069807368823567,[0, 9, 2, 7, 10, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨24192328439783039,[0, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31795458229321329,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t35198 : CornerProof.Search := .done
def c35199 : Cut := ⟨35199,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,8842797190035550),(16318180760227669,17678029156913308),(-12378143575827809,-11839963420357035),(10878787173485113,13598483966856391),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-4843621399236970,-4305441243766195)]⟩
def f35199 : AnnotatedLeaf := [⟨⟨8131439935726442,[2, 7, 10, 3, 1, 8, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨9767586511423068,[0, 9, 6, 2, 7, 3, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨54158567590778424,[0, 9, 6, 2, 7, 10, 11, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩]
def t35199 : CornerProof.Search := .done
def c35205 : Cut := ⟨35205,[(69563337894946331,70742377520284405),(342658391113877575,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-8879972565267777,-8610882487532389),(0,339962099171409),(-2152720621883098,-1076360310941549)]⟩
def f35205 : AnnotatedLeaf := [⟨⟨19465384902197818,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16411923455084889,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨36180285680645228,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) .terminal))⟩]
def t35205 : CornerProof.Search := .done
def c35218 : Cut := ⟨35218,[(70152857707615368,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(10878787173485113,12238635570170752),(-8610882487532389,-6458161865649292),(8159090380113834,9518938776799473),(-8610882487532389,-6458161865649292),(5439393586742556,5779355685913965),(-1076360310941549,-807270233206162)]⟩
def f35218 : AnnotatedLeaf := [⟨⟨28543706928343899,[0, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7900547804763343,[2, 7, 10, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨35613339304820693,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 11 true) .terminal .terminal))⟩]
def t35218 : CornerProof.Search := .done
def c35230 : Cut := ⟨35230,[(70742377520284405,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(0,679924198342819),(-9956332876209325,-9687242798473938),(-2719696793371279,-1359848396685640),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-3229080932824647,-2152720621883098)]⟩
def f35230 : AnnotatedLeaf := [⟨⟨14047897164865376,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11413191078682735,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨46596505794379823,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t35230 : CornerProof.Search := .done
def cuts : List Cut := [c35139,c35140,c35144,c35146,c35147,c35154,c35163,c35164,c35181,c35185,c35191,c35192,c35194,c35198,c35199,c35205,c35218,c35230]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f35139,t35139,c35139.box),(f35140,t35140,c35140.box),(f35144,t35144,c35144.box),(f35146,t35146,c35146.box),(f35147,t35147,c35147.box),(f35154,t35154,c35154.box),(f35163,t35163,c35163.box),(f35164,t35164,c35164.box),(f35181,t35181,c35181.box),(f35185,t35185,c35185.box),(f35191,t35191,c35191.box),(f35192,t35192,c35192.box),(f35194,t35194,c35194.box),(f35198,t35198,c35198.box),(f35199,t35199,c35199.box),(f35205,t35205,c35205.box),(f35218,t35218,c35218.box),(f35230,t35230,c35230.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check35139 : FifthStrict.CornerKernel.rawCheck f35139 t35139 c35139.box = true := check_of_batch batchCheckOK 0 rfl
theorem area35139 : StrictCut c35139 := physical c35139 f35139 t35139 check35139
theorem check35140 : FifthStrict.CornerKernel.rawCheck f35140 t35140 c35140.box = true := check_of_batch batchCheckOK 1 rfl
theorem area35140 : StrictCut c35140 := physical c35140 f35140 t35140 check35140
theorem check35144 : FifthStrict.CornerKernel.rawCheck f35144 t35144 c35144.box = true := check_of_batch batchCheckOK 2 rfl
theorem area35144 : StrictCut c35144 := physical c35144 f35144 t35144 check35144
theorem check35146 : FifthStrict.CornerKernel.rawCheck f35146 t35146 c35146.box = true := check_of_batch batchCheckOK 3 rfl
theorem area35146 : StrictCut c35146 := physical c35146 f35146 t35146 check35146
theorem check35147 : FifthStrict.CornerKernel.rawCheck f35147 t35147 c35147.box = true := check_of_batch batchCheckOK 4 rfl
theorem area35147 : StrictCut c35147 := physical c35147 f35147 t35147 check35147
theorem check35154 : FifthStrict.CornerKernel.rawCheck f35154 t35154 c35154.box = true := check_of_batch batchCheckOK 5 rfl
theorem area35154 : StrictCut c35154 := physical c35154 f35154 t35154 check35154
theorem check35163 : FifthStrict.CornerKernel.rawCheck f35163 t35163 c35163.box = true := check_of_batch batchCheckOK 6 rfl
theorem area35163 : StrictCut c35163 := physical c35163 f35163 t35163 check35163
theorem check35164 : FifthStrict.CornerKernel.rawCheck f35164 t35164 c35164.box = true := check_of_batch batchCheckOK 7 rfl
theorem area35164 : StrictCut c35164 := physical c35164 f35164 t35164 check35164
theorem check35181 : FifthStrict.CornerKernel.rawCheck f35181 t35181 c35181.box = true := check_of_batch batchCheckOK 8 rfl
theorem area35181 : StrictCut c35181 := physical c35181 f35181 t35181 check35181
theorem check35185 : FifthStrict.CornerKernel.rawCheck f35185 t35185 c35185.box = true := check_of_batch batchCheckOK 9 rfl
theorem area35185 : StrictCut c35185 := physical c35185 f35185 t35185 check35185
theorem check35191 : FifthStrict.CornerKernel.rawCheck f35191 t35191 c35191.box = true := check_of_batch batchCheckOK 10 rfl
theorem area35191 : StrictCut c35191 := physical c35191 f35191 t35191 check35191
theorem check35192 : FifthStrict.CornerKernel.rawCheck f35192 t35192 c35192.box = true := check_of_batch batchCheckOK 11 rfl
theorem area35192 : StrictCut c35192 := physical c35192 f35192 t35192 check35192
theorem check35194 : FifthStrict.CornerKernel.rawCheck f35194 t35194 c35194.box = true := check_of_batch batchCheckOK 12 rfl
theorem area35194 : StrictCut c35194 := physical c35194 f35194 t35194 check35194
theorem check35198 : FifthStrict.CornerKernel.rawCheck f35198 t35198 c35198.box = true := check_of_batch batchCheckOK 13 rfl
theorem area35198 : StrictCut c35198 := physical c35198 f35198 t35198 check35198
theorem check35199 : FifthStrict.CornerKernel.rawCheck f35199 t35199 c35199.box = true := check_of_batch batchCheckOK 14 rfl
theorem area35199 : StrictCut c35199 := physical c35199 f35199 t35199 check35199
theorem check35205 : FifthStrict.CornerKernel.rawCheck f35205 t35205 c35205.box = true := check_of_batch batchCheckOK 15 rfl
theorem area35205 : StrictCut c35205 := physical c35205 f35205 t35205 check35205
theorem check35218 : FifthStrict.CornerKernel.rawCheck f35218 t35218 c35218.box = true := check_of_batch batchCheckOK 16 rfl
theorem area35218 : StrictCut c35218 := physical c35218 f35218 t35218 check35218
theorem check35230 : FifthStrict.CornerKernel.rawCheck f35230 t35230 c35230.box = true := check_of_batch batchCheckOK 17 rfl
theorem area35230 : StrictCut c35230 := physical c35230 f35230 t35230 check35230
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area35139
  · exact area35140
  · exact area35144
  · exact area35146
  · exact area35147
  · exact area35154
  · exact area35163
  · exact area35164
  · exact area35181
  · exact area35185
  · exact area35191
  · exact area35192
  · exact area35194
  · exact area35198
  · exact area35199
  · exact area35205
  · exact area35218
  · exact area35230
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0401
