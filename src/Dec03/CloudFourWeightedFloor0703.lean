import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0703
def c33625 : Cut := ⟨33625,[(73100456770960552,75458536021636699),(350174768725407793,351943328163414903),(5305678314021330,7074237752028440),(-10878787173485114,-9518938776799475),(-9632587113396169,-8610882487532389),(-12238635570170754,-11558711371827934),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-3229080932824647,-1076360310941549)]⟩
def f33625 : AnnotatedLeaf := [⟨⟨8112534176666177,[6, 2, 1, 11, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21681980216592530,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14744169937528938,[0, 9, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10682666207669567,[0, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨16836243499470721,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33625 : CornerProof.Search := .done
def c33640 : Cut := ⟨33640,[(9432317002704587,11790396253380733),(435065621749749076,438602740625763297),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-13598483966856393),(11577949038068201,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]⟩
def f33640 : AnnotatedLeaf := [⟨⟨14093563650993350,[4, 12, 0, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7599879703820053,[4, 12, 0, 2, 6, 10, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5238888714407114,[2, 6, 10, 1, 7, 4, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12007881309405963,[8, 12, 0, 2, 6, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨33117380659301454,[9, 6, 10, 1, 11, 7, 8, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33640 : CornerProof.Search := .done
def c33674 : Cut := ⟨33674,[(66026219018932111,70742377520284405),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33674 : AnnotatedLeaf := [⟨⟨771249506637729,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10050039021454442,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13809309354916620,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40796517920615371,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6630478234303770,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33674 : CornerProof.Search := .done
def c33691 : Cut := ⟨33691,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-679924198342820,0),(-9149062643003164,-8610882487532389),(-5439393586742557,-4079545190056918),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33691 : AnnotatedLeaf := [⟨⟨16473437509967107,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨1808423530655589,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18641063319402169,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19856860120054488,[0, 9, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨15277809557848579,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33691 : CornerProof.Search := .done
def c33692 : Cut := ⟨33692,[(70742377520284405,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-1359848396685640,0),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33692 : AnnotatedLeaf := [⟨⟨771249506637729,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10050039021454442,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13809309354916620,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40796517920615371,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6630478234303770,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33692 : CornerProof.Search := .done
def c33701 : Cut := ⟨33701,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(5305678314021330,7074237752028440),(-4759469388399738,-4419507289228328),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-11839963420357035,-11301783264886261),(0,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f33701 : AnnotatedLeaf := [⟨⟨4262176423153941,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨18179427621593814,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5287691526648041,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨40587636286154315,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3740662180377823,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t33701 : CornerProof.Search := .done
def c33704 : Cut := ⟨33704,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-10225422953944712,-9687242798473938),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33704 : AnnotatedLeaf := [⟨⟨9699785647695336,[0, 9, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨31836320321255845,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3689488030013591,[0, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨2835056317682388,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨23996943721280773,[2, 7, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t33704 : CornerProof.Search := .done
def c33724 : Cut := ⟨33724,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f33724 : AnnotatedLeaf := [⟨⟨16000876369860752,[0, 9, 6, 2, 1, 11, 3, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4569099548005408,[0, 9, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨18859179548243687,[0, 9, 6, 2, 1, 11, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9553073071584789,[0, 6, 2, 10, 1, 11, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23075365500233297,[0, 6, 2, 7, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t33724 : CornerProof.Search := .done
def c33728 : Cut := ⟨33728,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(3739583090885507,4079545190056917),(-8610882487532389,-6458161865649292),(-1699810495857050,-1359848396685640),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-3229080932824647,-1076360310941549)]⟩
def f33728 : AnnotatedLeaf := [⟨⟨24405530984410844,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨13076956982963085,[0, 9, 6, 2, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨12731813645197630,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12246693675072316,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9596598750284058,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33728 : CornerProof.Search := .done
def c33733 : Cut := ⟨33733,[(66026219018932111,70742377520284405),(339563412097365133,360786125353450453),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(2719696793371278,4079545190056917),(0,2152720621883097)]⟩
def f33733 : AnnotatedLeaf := [⟨⟨20240801552090970,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3920764516183289,[0, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨19728894892443117,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨21656581665758398,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨6510551411452160,[0, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t33733 : CornerProof.Search := .done
def c33791 : Cut := ⟨33791,[(9432317002704587,14148475504056880),(382008838609535774,396157314113592655),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(0,4305441243766194),(-2719696793371279,0),(4305441243766194,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f33791 : AnnotatedLeaf := [⟨⟨3970656189459490,[0, 9, 2, 3, 1, 11, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨14790269533425082,[0, 9, 2, 3, 1, 11, 8, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨14631537101951930,[0, 6, 3, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12351522702695552,[0, 9, 6, 3, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26313608510395880,[0, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33791 : CornerProof.Search := .done
def c33802 : Cut := ⟨33802,[(64847179393594037,66026219018932111),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(1359848396685639,2719696793371278),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33802 : AnnotatedLeaf := [⟨⟨16443452438673590,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5332041241064087,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22007964664411272,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨18542199542622929,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9731936151156055,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33802 : CornerProof.Search := .done
def c33811 : Cut := ⟨33811,[(66026219018932111,68384298269608258),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(9518938776799473,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,8159090380113834),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-5381801554707744,-4305441243766195)]⟩
def f33811 : AnnotatedLeaf := [⟨⟨6920632620273889,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨21522995893611334,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨7820010328943844,[0, 9, 2, 7, 10, 1, 5]⟩,.terminal⟩,⟨⟨31615259079904934,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨4178696115193933,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33811 : CornerProof.Search := .done
def c33834 : Cut := ⟨33834,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(3399620991714097,4079545190056917),(-7534522176590841,-6996342021120067),(-2039772595028460,-1359848396685640),(-9149062643003164,-8610882487532389),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33834 : AnnotatedLeaf := [⟨⟨11941429375846503,[0, 6, 2, 1, 11, 4, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨30624752654071003,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5787283903762782,[0, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨487887629769596,[0, 9, 6, 2, 10, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23216240474478049,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33834 : CornerProof.Search := .done
def c33846 : Cut := ⟨33846,[(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(3537118876014220,10611356628042660),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(-1359848396685640,-679924198342820),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33846 : AnnotatedLeaf := [⟨⟨37806813251933445,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13731010564428691,[0, 9, 6, 2, 1, 11, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10035520280946928,[0, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨5669124437520140,[0, 9, 6, 2, 1, 11, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4815125503098729,[0, 9, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33846 : CornerProof.Search := .done
def c33851 : Cut := ⟨33851,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(4079545190056917,5439393586742556),(-11301783264886261,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-5919981710178518,-5381801554707744)]⟩
def f33851 : AnnotatedLeaf := [⟨⟨6920632620273889,[0, 9, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨21522995893611334,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7820010328943844,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨31615259079904934,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4178696115193933,[0, 9, 6, 2, 7, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩]
def t33851 : CornerProof.Search := .done
def c33867 : Cut := ⟨33867,[(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,14148475504056880),(1359848396685639,2719696793371278),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-4305441243766195,-362832323835118)]⟩
def f33867 : AnnotatedLeaf := [⟨⟨11900417580027034,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨7266030393058749,[0, 6, 2, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1409424057412530,[0, 6, 2, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨15589764016868341,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨35891957990561279,[0, 9, 6, 2, 10, 1, 11, 3, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 2 6 true (.side 12 true) .terminal .terminal))⟩]
def t33867 : CornerProof.Search := .done
def c33874 : Cut := ⟨33874,[(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(0,14148475504056880),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(-2152720621883098,0)]⟩
def f33874 : AnnotatedLeaf := [⟨⟨1108066587958892,[0, 2, 10, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨346407875791675,[0, 2, 3, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨5230043932978180,[9, 2, 3, 1, 8, 4, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10960259081223837,[4, 0, 6, 3, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨54412816559975349,[0, 6, 3, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33874 : CornerProof.Search := .done
def cuts : List Cut := [c33625,c33640,c33674,c33691,c33692,c33701,c33704,c33724,c33728,c33733,c33791,c33802,c33811,c33834,c33846,c33851,c33867,c33874]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33625,t33625,c33625.box),(f33640,t33640,c33640.box),(f33674,t33674,c33674.box),(f33691,t33691,c33691.box),(f33692,t33692,c33692.box),(f33701,t33701,c33701.box),(f33704,t33704,c33704.box),(f33724,t33724,c33724.box),(f33728,t33728,c33728.box),(f33733,t33733,c33733.box),(f33791,t33791,c33791.box),(f33802,t33802,c33802.box),(f33811,t33811,c33811.box),(f33834,t33834,c33834.box),(f33846,t33846,c33846.box),(f33851,t33851,c33851.box),(f33867,t33867,c33867.box),(f33874,t33874,c33874.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33625 : FifthStrict.CornerKernel.rawCheck f33625 t33625 c33625.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33625 : StrictCut c33625 := physical c33625 f33625 t33625 check33625
theorem check33640 : FifthStrict.CornerKernel.rawCheck f33640 t33640 c33640.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33640 : StrictCut c33640 := physical c33640 f33640 t33640 check33640
theorem check33674 : FifthStrict.CornerKernel.rawCheck f33674 t33674 c33674.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33674 : StrictCut c33674 := physical c33674 f33674 t33674 check33674
theorem check33691 : FifthStrict.CornerKernel.rawCheck f33691 t33691 c33691.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33691 : StrictCut c33691 := physical c33691 f33691 t33691 check33691
theorem check33692 : FifthStrict.CornerKernel.rawCheck f33692 t33692 c33692.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33692 : StrictCut c33692 := physical c33692 f33692 t33692 check33692
theorem check33701 : FifthStrict.CornerKernel.rawCheck f33701 t33701 c33701.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33701 : StrictCut c33701 := physical c33701 f33701 t33701 check33701
theorem check33704 : FifthStrict.CornerKernel.rawCheck f33704 t33704 c33704.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33704 : StrictCut c33704 := physical c33704 f33704 t33704 check33704
theorem check33724 : FifthStrict.CornerKernel.rawCheck f33724 t33724 c33724.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33724 : StrictCut c33724 := physical c33724 f33724 t33724 check33724
theorem check33728 : FifthStrict.CornerKernel.rawCheck f33728 t33728 c33728.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33728 : StrictCut c33728 := physical c33728 f33728 t33728 check33728
theorem check33733 : FifthStrict.CornerKernel.rawCheck f33733 t33733 c33733.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33733 : StrictCut c33733 := physical c33733 f33733 t33733 check33733
theorem check33791 : FifthStrict.CornerKernel.rawCheck f33791 t33791 c33791.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33791 : StrictCut c33791 := physical c33791 f33791 t33791 check33791
theorem check33802 : FifthStrict.CornerKernel.rawCheck f33802 t33802 c33802.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33802 : StrictCut c33802 := physical c33802 f33802 t33802 check33802
theorem check33811 : FifthStrict.CornerKernel.rawCheck f33811 t33811 c33811.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33811 : StrictCut c33811 := physical c33811 f33811 t33811 check33811
theorem check33834 : FifthStrict.CornerKernel.rawCheck f33834 t33834 c33834.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33834 : StrictCut c33834 := physical c33834 f33834 t33834 check33834
theorem check33846 : FifthStrict.CornerKernel.rawCheck f33846 t33846 c33846.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33846 : StrictCut c33846 := physical c33846 f33846 t33846 check33846
theorem check33851 : FifthStrict.CornerKernel.rawCheck f33851 t33851 c33851.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33851 : StrictCut c33851 := physical c33851 f33851 t33851 check33851
theorem check33867 : FifthStrict.CornerKernel.rawCheck f33867 t33867 c33867.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33867 : StrictCut c33867 := physical c33867 f33867 t33867 check33867
theorem check33874 : FifthStrict.CornerKernel.rawCheck f33874 t33874 c33874.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33874 : StrictCut c33874 := physical c33874 f33874 t33874 check33874
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33625
  · exact area33640
  · exact area33674
  · exact area33691
  · exact area33692
  · exact area33701
  · exact area33704
  · exact area33724
  · exact area33728
  · exact area33733
  · exact area33791
  · exact area33802
  · exact area33811
  · exact area33834
  · exact area33846
  · exact area33851
  · exact area33867
  · exact area33874
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0703
