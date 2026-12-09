import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0556
def c30748 : Cut := ⟨30748,[(0,4716158501352293),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-2719696793371279,0),(8610882487532388,10763603109415485),(1359848396685639,2719696793371278),(10763603109415485,12916323731298582),(0,2719696793371278),(0,4305441243766194)]⟩
def f30748 : AnnotatedLeaf := [⟨⟨31746518472628483,[0, 9, 5, 1, 11, 6, 4, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨14953522627226390,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3245286685723775,[0, 9, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨22112266252349286,[0, 2, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t30748 : CornerProof.Search := .done
def c30752 : Cut := ⟨30752,[(0,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(0,1359848396685639),(8610882487532388,10763603109415485),(-4079545190056918,-2719696793371279),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30752 : AnnotatedLeaf := [⟨⟨32542110259511324,[7, 0, 9, 1, 11, 4]⟩,.terminal⟩,⟨⟨1608727075898124,[7, 0, 9, 3, 1, 11, 4]⟩,.terminal⟩,⟨⟨4158328387720766,[0, 9, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨33748428314797720,[0, 9, 2, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30752 : CornerProof.Search := .done
def c30756 : Cut := ⟨30756,[(2358079250676146,3537118876014219),(123799160660497704,124683440379501259),(7074237752028440,10611356628042660),(-4079545190056918,-3399620991714099),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,3229080932824645)]⟩
def f30756 : AnnotatedLeaf := [⟨⟨6880113770455234,[4, 12, 0, 9, 2, 8, 10, 1, 6]⟩,(.rotate 8 .terminal)⟩,⟨⟨18618516479586639,[4, 0, 9, 2, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨24788055327254305,[4, 7, 12, 0, 9, 2, 1, 11, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨21770908460631756,[4, 12, 0, 9, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t30756 : CornerProof.Search := .done
def c30759 : Cut := ⟨30759,[(2358079250676146,3537118876014219),(121146321503487039,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10763603109415485,11301783264886259),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]⟩
def f30759 : AnnotatedLeaf := [⟨⟨30923604535756688,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨21476840122326280,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18110469224675457,[0, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1546680155169510,[4, 12, 0, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t30759 : CornerProof.Search := .done
def c30762 : Cut := ⟨30762,[(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(3537118876014220,10611356628042660),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(1359848396685639,2719696793371278),(10763603109415485,11839963420357033),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f30762 : AnnotatedLeaf := [⟨⟨30923604535756688,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨21476840122326280,[4, 12, 0, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨18110469224675457,[0, 10, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1546680155169510,[4, 12, 0, 10, 1, 11, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t30762 : CornerProof.Search := .done
def c30770 : Cut := ⟨30770,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(2719696793371278,5439393586742556),(12916323731298582,13992684042240130),(-1359848396685640,0),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30770 : AnnotatedLeaf := [⟨⟨15009041562280732,[9, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨737577713519746,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22582846296549319,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33728128465578137,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30770 : CornerProof.Search := .done
def c30771 : Cut := ⟨30771,[(4716158501352293,9432317002704587),(120262041784483484,123799160660497704),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(12916323731298582,13992684042240130),(-2719696793371279,-1359848396685640),(10763603109415485,11839963420357033),(-5439393586742557,0),(2152720621883097,4305441243766194)]⟩
def f30771 : AnnotatedLeaf := [⟨⟨15009041562280732,[9, 1, 11, 4, 7]⟩,.terminal⟩,⟨⟨737577713519746,[0, 8, 5, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22582846296549319,[0, 5, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33728128465578137,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t30771 : CornerProof.Search := .done
def c30775 : Cut := ⟨30775,[(9432317002704587,18864634005409174),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(3229080932824645,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f30775 : AnnotatedLeaf := [⟨⟨19439232568343451,[0, 9, 8, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨4200231820008628,[0, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨37813404394304284,[0, 9, 2, 10, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨10604725255271571,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩]
def t30775 : CornerProof.Search := .done
def c30781 : Cut := ⟨30781,[(14148475504056880,16506554754733027),(134410517288540364,141484755040568805),(0,7074237752028440),(0,2719696793371278),(2152720621883097,4305441243766194),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645),(-2719696793371279,0),(0,2152720621883097)]⟩
def f30781 : AnnotatedLeaf := [⟨⟨17602239736108953,[0, 8, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18264670962707148,[0, 9, 2, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨13180589264882754,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨23010094074229079,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30781 : CornerProof.Search := .done
def c30792 : Cut := ⟨30792,[(56593902016227524,58951981266903670),(198078657056796327,212227132560853208),(0,14148475504056880),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647),(-5439393586742557,0),(-4305441243766195,-1063706276852548),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f30792 : AnnotatedLeaf := [⟨⟨38404772099187708,[0, 2, 1, 6]⟩,.terminal⟩,⟨⟨8609419358085448,[0, 7, 2, 1, 5, 4]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨9789115014678591,[2, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨15254287565976187,[0, 2, 1, 4]⟩,.terminal⟩]
def t30792 : CornerProof.Search := .done
def c30833 : Cut := ⟨30833,[(9432317002704587,11790396253380733),(127336279536511924,134410517288540364),(8842797190035550,10611356628042660),(5439393586742556,8159090380113834),(5381801554707742,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,-1359848396685640),(2152720621883097,3229080932824645)]⟩
def f30833 : AnnotatedLeaf := [⟨⟨34421496179024635,[0, 9, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨1124850532100649,[0, 9, 2, 5, 3, 1, 11, 4, 7, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5908554600743200,[0, 9, 2, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 2 6 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨30602692726059450,[0, 9, 8, 1, 11, 4, 12]⟩,(.rotate 6 .terminal)⟩]
def t30833 : CornerProof.Search := .done
def c30834 : Cut := ⟨30834,[(9432317002704587,11790396253380733),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(6799241983428195,8159090380113834),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f30834 : AnnotatedLeaf := [⟨⟨7704414175198327,[0, 9, 8, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9591067104957017,[0, 9, 8, 5, 10, 1, 4, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨15544457531931075,[0, 9, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨39217655225841515,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t30834 : CornerProof.Search := .done
def c30845 : Cut := ⟨30845,[(16506554754733027,17685594380071100),(155633230544625685,159170349420639905),(0,7074237752028440),(8159090380113834,10878787173485113),(4305441243766194,4843621399236968),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30845 : AnnotatedLeaf := [⟨⟨1805786509135754,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24721166784724688,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15925966231847645,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨29604674512219847,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30845 : CornerProof.Search := .done
def c30846 : Cut := ⟨30846,[(16506554754733027,17685594380071100),(155633230544625685,159170349420639905),(0,7074237752028440),(8159090380113834,10878787173485113),(4843621399236968,5381801554707742),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30846 : AnnotatedLeaf := [⟨⟨1805786509135754,[0, 8, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨24721166784724688,[0, 2, 10, 1, 11, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15925966231847645,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨29604674512219847,[0, 2, 10, 1, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t30846 : CornerProof.Search := .done
def c30847 : Cut := ⟨30847,[(16506554754733027,17685594380071100),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(5439393586742556,8159090380113834),(4305441243766194,4843621399236968),(0,3875162291335635),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f30847 : AnnotatedLeaf := [⟨⟨520825660407491,[0, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨47446321353121768,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨3201878038153823,[9, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨20888568986244852,[0, 2, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t30847 : CornerProof.Search := .done
def c30857 : Cut := ⟨30857,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(5305678314021330,6189958033024885),(13598483966856391,16318180760227669),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-8072702332061615),(2039772595028458,2719696793371278),(-2690900777353873,-2152720621883098)]⟩
def f30857 : AnnotatedLeaf := [⟨⟨14412296669313226,[0, 9, 8, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨8050346463511,[0, 9, 2, 10, 1, 3, 6]⟩,.terminal⟩,⟨⟨24349303266456014,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33287943755695183,[8, 10, 1, 6, 12, 0, 9, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t30857 : CornerProof.Search := .done
def c30863 : Cut := ⟨30863,[(63668139768255964,66026219018932111),(210458573122846097,212227132560853208),(3537118876014220,7074237752028440),(10878787173485113,13598483966856391),(-7534522176590841,-6996342021120067),(4079545190056917,5439393586742556),(-8610882487532389,-7534522176590841),(0,2719696793371278),(-3977938037711931,0)]⟩
def f30863 : AnnotatedLeaf := [⟨⟨17779557820758830,[2, 8, 10, 1, 6, 0, 9]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25088547286749340,[2, 8, 1, 3, 6, 12, 0, 7]⟩,(.cut 3 7 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1251792304595247,[0, 9, 7, 2, 10, 1, 3, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27937696625824517,[0, 9, 7, 2, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t30863 : CornerProof.Search := .done
def c30867 : Cut := ⟨30867,[(0,4716158501352293),(118493482346476374,120262041784483484),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(8610882487532388,10763603109415485),(9518938776799473,10878787173485113),(8610882487532388,10763603109415485),(0,2719696793371278),(2152720621883097,3229080932824645)]⟩
def f30867 : AnnotatedLeaf := [⟨⟨22027687980801234,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 1 4 true (.side 5 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨8801131820813955,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨9529552814842911,[0, 2, 5, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨31699221421469835,[0, 9, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 10 true) (.cut 0 3 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t30867 : CornerProof.Search := .done
def cuts : List Cut := [c30748,c30752,c30756,c30759,c30762,c30770,c30771,c30775,c30781,c30792,c30833,c30834,c30845,c30846,c30847,c30857,c30863,c30867]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f30748,t30748,c30748.box),(f30752,t30752,c30752.box),(f30756,t30756,c30756.box),(f30759,t30759,c30759.box),(f30762,t30762,c30762.box),(f30770,t30770,c30770.box),(f30771,t30771,c30771.box),(f30775,t30775,c30775.box),(f30781,t30781,c30781.box),(f30792,t30792,c30792.box),(f30833,t30833,c30833.box),(f30834,t30834,c30834.box),(f30845,t30845,c30845.box),(f30846,t30846,c30846.box),(f30847,t30847,c30847.box),(f30857,t30857,c30857.box),(f30863,t30863,c30863.box),(f30867,t30867,c30867.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check30748 : FifthStrict.CornerKernel.rawCheck f30748 t30748 c30748.box = true := check_of_batch batchCheckOK 0 rfl
theorem area30748 : StrictCut c30748 := physical c30748 f30748 t30748 check30748
theorem check30752 : FifthStrict.CornerKernel.rawCheck f30752 t30752 c30752.box = true := check_of_batch batchCheckOK 1 rfl
theorem area30752 : StrictCut c30752 := physical c30752 f30752 t30752 check30752
theorem check30756 : FifthStrict.CornerKernel.rawCheck f30756 t30756 c30756.box = true := check_of_batch batchCheckOK 2 rfl
theorem area30756 : StrictCut c30756 := physical c30756 f30756 t30756 check30756
theorem check30759 : FifthStrict.CornerKernel.rawCheck f30759 t30759 c30759.box = true := check_of_batch batchCheckOK 3 rfl
theorem area30759 : StrictCut c30759 := physical c30759 f30759 t30759 check30759
theorem check30762 : FifthStrict.CornerKernel.rawCheck f30762 t30762 c30762.box = true := check_of_batch batchCheckOK 4 rfl
theorem area30762 : StrictCut c30762 := physical c30762 f30762 t30762 check30762
theorem check30770 : FifthStrict.CornerKernel.rawCheck f30770 t30770 c30770.box = true := check_of_batch batchCheckOK 5 rfl
theorem area30770 : StrictCut c30770 := physical c30770 f30770 t30770 check30770
theorem check30771 : FifthStrict.CornerKernel.rawCheck f30771 t30771 c30771.box = true := check_of_batch batchCheckOK 6 rfl
theorem area30771 : StrictCut c30771 := physical c30771 f30771 t30771 check30771
theorem check30775 : FifthStrict.CornerKernel.rawCheck f30775 t30775 c30775.box = true := check_of_batch batchCheckOK 7 rfl
theorem area30775 : StrictCut c30775 := physical c30775 f30775 t30775 check30775
theorem check30781 : FifthStrict.CornerKernel.rawCheck f30781 t30781 c30781.box = true := check_of_batch batchCheckOK 8 rfl
theorem area30781 : StrictCut c30781 := physical c30781 f30781 t30781 check30781
theorem check30792 : FifthStrict.CornerKernel.rawCheck f30792 t30792 c30792.box = true := check_of_batch batchCheckOK 9 rfl
theorem area30792 : StrictCut c30792 := physical c30792 f30792 t30792 check30792
theorem check30833 : FifthStrict.CornerKernel.rawCheck f30833 t30833 c30833.box = true := check_of_batch batchCheckOK 10 rfl
theorem area30833 : StrictCut c30833 := physical c30833 f30833 t30833 check30833
theorem check30834 : FifthStrict.CornerKernel.rawCheck f30834 t30834 c30834.box = true := check_of_batch batchCheckOK 11 rfl
theorem area30834 : StrictCut c30834 := physical c30834 f30834 t30834 check30834
theorem check30845 : FifthStrict.CornerKernel.rawCheck f30845 t30845 c30845.box = true := check_of_batch batchCheckOK 12 rfl
theorem area30845 : StrictCut c30845 := physical c30845 f30845 t30845 check30845
theorem check30846 : FifthStrict.CornerKernel.rawCheck f30846 t30846 c30846.box = true := check_of_batch batchCheckOK 13 rfl
theorem area30846 : StrictCut c30846 := physical c30846 f30846 t30846 check30846
theorem check30847 : FifthStrict.CornerKernel.rawCheck f30847 t30847 c30847.box = true := check_of_batch batchCheckOK 14 rfl
theorem area30847 : StrictCut c30847 := physical c30847 f30847 t30847 check30847
theorem check30857 : FifthStrict.CornerKernel.rawCheck f30857 t30857 c30857.box = true := check_of_batch batchCheckOK 15 rfl
theorem area30857 : StrictCut c30857 := physical c30857 f30857 t30857 check30857
theorem check30863 : FifthStrict.CornerKernel.rawCheck f30863 t30863 c30863.box = true := check_of_batch batchCheckOK 16 rfl
theorem area30863 : StrictCut c30863 := physical c30863 f30863 t30863 check30863
theorem check30867 : FifthStrict.CornerKernel.rawCheck f30867 t30867 c30867.box = true := check_of_batch batchCheckOK 17 rfl
theorem area30867 : StrictCut c30867 := physical c30867 f30867 t30867 check30867
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area30748
  · exact area30752
  · exact area30756
  · exact area30759
  · exact area30762
  · exact area30770
  · exact area30771
  · exact area30775
  · exact area30781
  · exact area30792
  · exact area30833
  · exact area30834
  · exact area30845
  · exact area30846
  · exact area30847
  · exact area30857
  · exact area30863
  · exact area30867
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0556
