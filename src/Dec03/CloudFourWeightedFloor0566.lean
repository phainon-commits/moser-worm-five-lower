import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0566
def c31857 : Cut := ⟨31857,[(68384298269608258,69563337894946331),(343984810692382908,344869090411386463),(3537118876014220,10611356628042660),(679924198342819,1359848396685639),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-9149062643003164,-8610882487532389),(-1359848396685640,0),(-4305441243766195,0)]⟩
def f31857 : AnnotatedLeaf := [⟨⟨25437002416280182,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13657217030892796,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6789178888219220,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨26174195702535736,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t31857 : CornerProof.Search := .done
def c31858 : Cut := ⟨31858,[(68384298269608258,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f31858 : AnnotatedLeaf := [⟨⟨4466958484917397,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨16166853831967716,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31817162152556199,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨19606619568486622,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t31858 : CornerProof.Search := .done
def c31869 : Cut := ⟨31869,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(2039772595028458,2719696793371278),(-9149062643003164,-8610882487532389),(-3399620991714099,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31869 : AnnotatedLeaf := [⟨⟨34898031855429497,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3716234439826183,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19975316731958082,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13468011010714172,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31869 : CornerProof.Search := .done
def c31872 : Cut := ⟨31872,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,14148475504056880),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-3399620991714099),(-10763603109415486,-9687242798473938),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f31872 : AnnotatedLeaf := [⟨⟨7064467864596907,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29055814844851900,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23137123037664256,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12800188290814871,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t31872 : CornerProof.Search := .done
def c31881 : Cut := ⟨31881,[(73100456770960552,75458536021636699),(343100530973379353,344869090411386463),(0,7074237752028440),(1359848396685639,2039772595028458),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31881 : AnnotatedLeaf := [⟨⟨2178180587469330,[0, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15800104601435883,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30348027353671357,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨23731281495351364,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31881 : CornerProof.Search := .done
def c31894 : Cut := ⟨31894,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,10611356628042660),(0,1359848396685639),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f31894 : AnnotatedLeaf := [⟨⟨8956755327077985,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨25330815221898533,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨55498975045295,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37714524513906122,[0, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31894 : CornerProof.Search := .done
def c31896 : Cut := ⟨31896,[(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(1359848396685639,2719696793371278),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-9254356802291)]⟩
def f31896 : AnnotatedLeaf := [⟨⟨9134234775417225,[0, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20856177080112170,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13446953836181250,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨28620228346217288,[0, 9, 6, 2, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t31896 : CornerProof.Search := .done
def c31897 : Cut := ⟨31897,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(3537118876014220,10611356628042660),(0,1359848396685639),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-348824327554145)]⟩
def f31897 : AnnotatedLeaf := [⟨⟨18238435459474720,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25645039417268965,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20375850041715259,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨7798269119468989,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t31897 : CornerProof.Search := .done
def c31904 : Cut := ⟨31904,[(61310060517579817,66026219018932111),(343100530973379353,346637649849393573),(0,14148475504056880),(2719696793371278,4079545190056917),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31904 : AnnotatedLeaf := [⟨⟨19906617113766533,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨19151831757805368,[0, 9, 6, 2, 7, 10, 1, 8, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨6537734280649574,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26461410885706459,[0, 9, 6, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t31904 : CornerProof.Search := .done
def c31919 : Cut := ⟨31919,[(68384298269608258,70742377520284405),(339563412097365133,341331971535372243),(7074237752028440,14148475504056880),(2719696793371278,4079545190056917),(-7534522176590841,-6458161865649292),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f31919 : AnnotatedLeaf := [⟨⟨3302816607415345,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨14254772441932813,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨13663845982920161,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨40836159005659616,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t31919 : CornerProof.Search := .done
def c31922 : Cut := ⟨31922,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-8072702332061615,-7534522176590841),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31922 : AnnotatedLeaf := [⟨⟨9543053535191410,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12047806849003191,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨28889359064435713,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21577374589297621,[0, 6, 2, 7, 10, 1, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t31922 : CornerProof.Search := .done
def c31926 : Cut := ⟨31926,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-7534522176590841,-6458161865649292),(-2719696793371279,-1359848396685640),(-9687242798473938,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31926 : AnnotatedLeaf := [⟨⟨12172872963576774,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11509979343397638,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨15818884900112394,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨32555856830841127,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t31926 : CornerProof.Search := .done
def c31928 : Cut := ⟨31928,[(68973818082277294,69563337894946331),(342216251254375798,343100530973379353),(5305678314021330,7074237752028440),(0,679924198342819),(-7534522176590841,-6996342021120067),(-2719696793371279,-2039772595028460),(-8745427526400083,-8610882487532389),(0,679924198342819),(-2152720621883098,-1076360310941549)]⟩
def f31928 : AnnotatedLeaf := [⟨⟨5807172586543612,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨446752254729600,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16224072805614122,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨49579596391040600,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5, 12]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t31928 : CornerProof.Search := .done
def c31932 : Cut := ⟨31932,[(69563337894946331,70742377520284405),(345753370130390018,346637649849393573),(0,7074237752028440),(1359848396685639,2039772595028458),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f31932 : AnnotatedLeaf := [⟨⟨18964275477090411,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16232299925579881,[2, 7, 10, 1, 8, 4, 5, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25505650533198612,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨11355368102059030,[6, 2, 7, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩]
def t31932 : CornerProof.Search := .done
def c31933 : Cut := ⟨31933,[(70742377520284405,71921417145622478),(343984810692382908,344869090411386463),(5305678314021330,7074237752028440),(0,1359848396685639),(-8072702332061615,-7534522176590841),(-3399620991714099,-2719696793371279),(-9687242798473938,-8610882487532389),(0,679924198342819),(-2152720621883098,-1614540466412324)]⟩
def f31933 : AnnotatedLeaf := [⟨⟨9280375502461487,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23075371192783226,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20892097070164137,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18809750272519084,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t31933 : CornerProof.Search := .done
def c31942 : Cut := ⟨31942,[(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-862905541274875)]⟩
def f31942 : AnnotatedLeaf := [⟨⟨3130196296526397,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12746395423368113,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨42354542391044649,[0, 9, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13826459926988776,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t31942 : CornerProof.Search := .done
def c31944 : Cut := ⟨31944,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(4079545190056917,4759469388399736),(-8610882487532389,-7534522176590841),(-679924198342820,0),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-3229080932824647,-1076360310941549)]⟩
def f31944 : AnnotatedLeaf := [⟨⟨9679468288480402,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9741638787982792,[0, 9, 6, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21406214096509103,[0, 6, 2, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31230272864955636,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t31944 : CornerProof.Search := .done
def c31948 : Cut := ⟨31948,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(4079545190056917,4759469388399736),(-9687242798473938,-9149062643003164),(-679924198342820,0),(-11301783264886261,-10763603109415486),(679924198342819,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f31948 : AnnotatedLeaf := [⟨⟨13501079479098355,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8807726693544353,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨6967155604025316,[0, 9, 6, 2, 7, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨42781632261259910,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t31948 : CornerProof.Search := .done
def cuts : List Cut := [c31857,c31858,c31869,c31872,c31881,c31894,c31896,c31897,c31904,c31919,c31922,c31926,c31928,c31932,c31933,c31942,c31944,c31948]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f31857,t31857,c31857.box),(f31858,t31858,c31858.box),(f31869,t31869,c31869.box),(f31872,t31872,c31872.box),(f31881,t31881,c31881.box),(f31894,t31894,c31894.box),(f31896,t31896,c31896.box),(f31897,t31897,c31897.box),(f31904,t31904,c31904.box),(f31919,t31919,c31919.box),(f31922,t31922,c31922.box),(f31926,t31926,c31926.box),(f31928,t31928,c31928.box),(f31932,t31932,c31932.box),(f31933,t31933,c31933.box),(f31942,t31942,c31942.box),(f31944,t31944,c31944.box),(f31948,t31948,c31948.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check31857 : FifthStrict.CornerKernel.rawCheck f31857 t31857 c31857.box = true := check_of_batch batchCheckOK 0 rfl
theorem area31857 : StrictCut c31857 := physical c31857 f31857 t31857 check31857
theorem check31858 : FifthStrict.CornerKernel.rawCheck f31858 t31858 c31858.box = true := check_of_batch batchCheckOK 1 rfl
theorem area31858 : StrictCut c31858 := physical c31858 f31858 t31858 check31858
theorem check31869 : FifthStrict.CornerKernel.rawCheck f31869 t31869 c31869.box = true := check_of_batch batchCheckOK 2 rfl
theorem area31869 : StrictCut c31869 := physical c31869 f31869 t31869 check31869
theorem check31872 : FifthStrict.CornerKernel.rawCheck f31872 t31872 c31872.box = true := check_of_batch batchCheckOK 3 rfl
theorem area31872 : StrictCut c31872 := physical c31872 f31872 t31872 check31872
theorem check31881 : FifthStrict.CornerKernel.rawCheck f31881 t31881 c31881.box = true := check_of_batch batchCheckOK 4 rfl
theorem area31881 : StrictCut c31881 := physical c31881 f31881 t31881 check31881
theorem check31894 : FifthStrict.CornerKernel.rawCheck f31894 t31894 c31894.box = true := check_of_batch batchCheckOK 5 rfl
theorem area31894 : StrictCut c31894 := physical c31894 f31894 t31894 check31894
theorem check31896 : FifthStrict.CornerKernel.rawCheck f31896 t31896 c31896.box = true := check_of_batch batchCheckOK 6 rfl
theorem area31896 : StrictCut c31896 := physical c31896 f31896 t31896 check31896
theorem check31897 : FifthStrict.CornerKernel.rawCheck f31897 t31897 c31897.box = true := check_of_batch batchCheckOK 7 rfl
theorem area31897 : StrictCut c31897 := physical c31897 f31897 t31897 check31897
theorem check31904 : FifthStrict.CornerKernel.rawCheck f31904 t31904 c31904.box = true := check_of_batch batchCheckOK 8 rfl
theorem area31904 : StrictCut c31904 := physical c31904 f31904 t31904 check31904
theorem check31919 : FifthStrict.CornerKernel.rawCheck f31919 t31919 c31919.box = true := check_of_batch batchCheckOK 9 rfl
theorem area31919 : StrictCut c31919 := physical c31919 f31919 t31919 check31919
theorem check31922 : FifthStrict.CornerKernel.rawCheck f31922 t31922 c31922.box = true := check_of_batch batchCheckOK 10 rfl
theorem area31922 : StrictCut c31922 := physical c31922 f31922 t31922 check31922
theorem check31926 : FifthStrict.CornerKernel.rawCheck f31926 t31926 c31926.box = true := check_of_batch batchCheckOK 11 rfl
theorem area31926 : StrictCut c31926 := physical c31926 f31926 t31926 check31926
theorem check31928 : FifthStrict.CornerKernel.rawCheck f31928 t31928 c31928.box = true := check_of_batch batchCheckOK 12 rfl
theorem area31928 : StrictCut c31928 := physical c31928 f31928 t31928 check31928
theorem check31932 : FifthStrict.CornerKernel.rawCheck f31932 t31932 c31932.box = true := check_of_batch batchCheckOK 13 rfl
theorem area31932 : StrictCut c31932 := physical c31932 f31932 t31932 check31932
theorem check31933 : FifthStrict.CornerKernel.rawCheck f31933 t31933 c31933.box = true := check_of_batch batchCheckOK 14 rfl
theorem area31933 : StrictCut c31933 := physical c31933 f31933 t31933 check31933
theorem check31942 : FifthStrict.CornerKernel.rawCheck f31942 t31942 c31942.box = true := check_of_batch batchCheckOK 15 rfl
theorem area31942 : StrictCut c31942 := physical c31942 f31942 t31942 check31942
theorem check31944 : FifthStrict.CornerKernel.rawCheck f31944 t31944 c31944.box = true := check_of_batch batchCheckOK 16 rfl
theorem area31944 : StrictCut c31944 := physical c31944 f31944 t31944 check31944
theorem check31948 : FifthStrict.CornerKernel.rawCheck f31948 t31948 c31948.box = true := check_of_batch batchCheckOK 17 rfl
theorem area31948 : StrictCut c31948 := physical c31948 f31948 t31948 check31948
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area31857
  · exact area31858
  · exact area31869
  · exact area31872
  · exact area31881
  · exact area31894
  · exact area31896
  · exact area31897
  · exact area31904
  · exact area31919
  · exact area31922
  · exact area31926
  · exact area31928
  · exact area31932
  · exact area31933
  · exact area31942
  · exact area31944
  · exact area31948
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0566
