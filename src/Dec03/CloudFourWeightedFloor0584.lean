import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0584
def c33613 : Cut := ⟨33613,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,6189958033024885),(-10538825074313705,-10368844024728000),(-8879972565267777,-8610882487532389),(-11728692421413639,-11558711371827934),(-10359967992812406,-10225422953944712),(-2719696793371279,-2039772595028460),(-2152720621883098,-1614540466412324)]⟩
def f33613 : AnnotatedLeaf := [⟨⟨10022993788799375,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨22959783606186986,[6, 2, 10, 1, 11, 4, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6886393733890827,[2, 7, 1, 11, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨32188422909050746,[0, 9, 6, 2, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t33613 : CornerProof.Search := .done
def c33614 : Cut := ⟨33614,[(72510936958291515,73100456770960552),(346637649849393573,347079789708895350),(5305678314021330,7074237752028440),(-10538825074313705,-10198862975142295),(-8879972565267777,-8610882487532389),(-11898673470999344,-11558711371827934),(-10225422953944712,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1614540466412324)]⟩
def f33614 : AnnotatedLeaf := [⟨⟨9166025144754878,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨2884131070044325,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨38439132258501536,[0, 9, 6, 2, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21568305564627195,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33614 : CornerProof.Search := .done
def c33618 : Cut := ⟨33618,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(7074237752028440,8842797190035550),(-4759469388399738,-4079545190056918),(-8610882487532389,-8072702332061615),(-6799241983428197,-5439393586742557),(-10225422953944712,-9687242798473938),(-679924198342820,0),(-2690900777353873,-2152720621883098)]⟩
def f33618 : AnnotatedLeaf := [⟨⟨11752127302895026,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19464799775068845,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5215012075573566,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨35625654884390497,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t33618 : CornerProof.Search := .done
def c33634 : Cut := ⟨33634,[(7074237752028440,9432317002704587),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(10763603109415485,11839963420357033),(-16998104958570491,-16318180760227671),(13300575174961475,16870196694329667),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f33634 : AnnotatedLeaf := [⟨⟨3190656941379860,[2, 1, 11, 8, 0]⟩,.terminal⟩,⟨⟨3169668870079621,[9, 2, 1, 11, 8]⟩,.terminal⟩,⟨⟨43506143512298345,[9, 2, 6, 10, 1, 11, 4, 8]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22191124714170108,[8, 0, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t33634 : CornerProof.Search := .done
def c33666 : Cut := ⟨33666,[(65436699206263074,66026219018932111),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-10763603109415486,-8610882487532389),(1359848396685639,1529829446271343),(-2152720621883098,-1076360310941549)]⟩
def f33666 : AnnotatedLeaf := [⟨⟨10721301554720331,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨12876944400272042,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24848505667871822,[0, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23610842415063738,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩]
def t33666 : CornerProof.Search := .done
def c33667 : Cut := ⟨33667,[(66026219018932111,75458536021636699),(340447691816368688,341331971535372243),(3537118876014220,7074237752028440),(-1359848396685640,0),(-6996342021120067,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33667 : AnnotatedLeaf := [⟨⟨18830827911408712,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨8279439676639289,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨14201026037379437,[0, 9, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30746300412500497,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33667 : CornerProof.Search := .done
def c33668 : Cut := ⟨33668,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-13992684042240132,-12916323731298583),(-8159090380113836,-2719696793371279),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33668 : AnnotatedLeaf := [⟨⟨26423157329644600,[0, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23247598114715907,[0, 6, 2, 10, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7280386420238539,[0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15106452173328889,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33668 : CornerProof.Search := .done
def c33672 : Cut := ⟨33672,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-2719696793371279,0),(-7534522176590841,-6458161865649292),(-5439393586742557,-2719696793371279),(-7534522176590841,-6458161865649292),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33672 : AnnotatedLeaf := [⟨⟨9997756471180963,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8428612722927242,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11537586757863803,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨42093638085955926,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33672 : CornerProof.Search := .done
def c33675 : Cut := ⟨33675,[(66026219018932111,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]⟩
def f33675 : AnnotatedLeaf := [⟨⟨14497239962604987,[0, 6, 2, 7, 1, 11, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1204089241845209,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨46451880726768555,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨9904384106709184,[0, 6, 2, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t33675 : CornerProof.Search := .done
def c33679 : Cut := ⟨33679,[(69563337894946331,70742377520284405),(341331971535372243,342216251254375798),(3537118876014220,7074237752028440),(-1359848396685640,0),(-7534522176590841,-6996342021120067),(-2719696793371279,0),(-9149062643003164,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33679 : AnnotatedLeaf := [⟨⟨4125559544188112,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16238867094346443,[0, 6, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) .terminal)⟩,⟨⟨13645050020436847,[0, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨38048117378956531,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 6 true (.side 5 true) .terminal .terminal))⟩]
def t33679 : CornerProof.Search := .done
def c33694 : Cut := ⟨33694,[(70742377520284405,75458536021636699),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-5439393586742557,-2719696793371279),(-9149062643003164,-8610882487532389),(-6799241983428197,-5439393586742557),(-9687242798473938,-9149062643003164),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f33694 : AnnotatedLeaf := [⟨⟨11418065054343461,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨5396228710013234,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨44452695814575456,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10790604458995783,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 3 7 true (.side 7 true) .terminal .terminal)⟩]
def t33694 : CornerProof.Search := .done
def c33695 : Cut := ⟨33695,[(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(-12238635570170754,-10878787173485114),(-13992684042240132,-12916323731298583),(-8159090380113836,-5439393586742557),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33695 : AnnotatedLeaf := [⟨⟨38200366322180318,[0, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4757978642879881,[2, 7, 1, 11, 8, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨27692258832751430,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1406990240116305,[0, 6, 2, 1, 11, 5]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩]
def t33695 : CornerProof.Search := .done
def c33709 : Cut := ⟨33709,[(9432317002704587,18864634005409174),(360786125353450453,367860363105478894),(0,14148475504056880),(0,2719696793371278),(0,4305441243766194),(-5439393586742557,0),(1614540466412322,2152720621883097),(-5439393586742557,0),(0,4305441243766194)]⟩
def f33709 : AnnotatedLeaf := [⟨⟨876206149031384,[0, 2, 3, 1, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨232438703336374,[0, 2, 10, 1, 8, 4, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨1401560990037484,[0, 2, 3, 1, 11, 8, 4, 5]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨69547388195522692,[0, 6, 7, 3, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t33709 : CornerProof.Search := .done
def c33713 : Cut := ⟨33713,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-8159090380113836,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(0,2152720621883097)]⟩
def f33713 : AnnotatedLeaf := [⟨⟨1921192798825395,[0, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨27101855512462420,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9287375033031144,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33747170693608976,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t33713 : CornerProof.Search := .done
def c33722 : Cut := ⟨33722,[(66026219018932111,67205258644270184),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(0,679924198342819),(-5919981710178518,-5381801554707744),(-4079545190056918,-3399620991714099),(-6458161865649292,-5919981710178518),(-679924198342820,0),(-1614540466412324,0)]⟩
def f33722 : AnnotatedLeaf := [⟨⟨2402307949101840,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4657352730164354,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨27304573601255274,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨37693359757406466,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33722 : CornerProof.Search := .done
def c33727 : Cut := ⟨33727,[(66026219018932111,68384298269608258),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-7534522176590841,-5381801554707744),(-4079545190056918,-3739583090885509),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33727 : AnnotatedLeaf := [⟨⟨19608161221102903,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨30307406151761762,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11320384849409171,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10821641815654098,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33727 : CornerProof.Search := .done
def c33735 : Cut := ⟨33735,[(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(0,14148475504056880),(2039772595028458,2719696793371278),(-3767261088295421,-3229080932824647),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33735 : AnnotatedLeaf := [⟨⟨32785150580253277,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨16939829982673782,[0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10092610071551298,[0, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12240003403449577,[0, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩]
def t33735 : CornerProof.Search := .done
def c33736 : Cut := ⟨33736,[(68384298269608258,69563337894946331),(342216251254375798,343100530973379353),(4421398595017775,7074237752028440),(1359848396685639,2039772595028458),(-8072702332061615,-7534522176590841),(-2719696793371279,-2039772595028460),(-9149062643003164,-8610882487532389),(-679924198342820,0),(-2152720621883098,-1614540466412324)]⟩
def f33736 : AnnotatedLeaf := [⟨⟨17355925694754668,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16758258608698665,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3081729638200546,[6, 2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34861680096274055,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33736 : CornerProof.Search := .done
def cuts : List Cut := [c33613,c33614,c33618,c33634,c33666,c33667,c33668,c33672,c33675,c33679,c33694,c33695,c33709,c33713,c33722,c33727,c33735,c33736]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33613,t33613,c33613.box),(f33614,t33614,c33614.box),(f33618,t33618,c33618.box),(f33634,t33634,c33634.box),(f33666,t33666,c33666.box),(f33667,t33667,c33667.box),(f33668,t33668,c33668.box),(f33672,t33672,c33672.box),(f33675,t33675,c33675.box),(f33679,t33679,c33679.box),(f33694,t33694,c33694.box),(f33695,t33695,c33695.box),(f33709,t33709,c33709.box),(f33713,t33713,c33713.box),(f33722,t33722,c33722.box),(f33727,t33727,c33727.box),(f33735,t33735,c33735.box),(f33736,t33736,c33736.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33613 : FifthStrict.CornerKernel.rawCheck f33613 t33613 c33613.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33613 : StrictCut c33613 := physical c33613 f33613 t33613 check33613
theorem check33614 : FifthStrict.CornerKernel.rawCheck f33614 t33614 c33614.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33614 : StrictCut c33614 := physical c33614 f33614 t33614 check33614
theorem check33618 : FifthStrict.CornerKernel.rawCheck f33618 t33618 c33618.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33618 : StrictCut c33618 := physical c33618 f33618 t33618 check33618
theorem check33634 : FifthStrict.CornerKernel.rawCheck f33634 t33634 c33634.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33634 : StrictCut c33634 := physical c33634 f33634 t33634 check33634
theorem check33666 : FifthStrict.CornerKernel.rawCheck f33666 t33666 c33666.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33666 : StrictCut c33666 := physical c33666 f33666 t33666 check33666
theorem check33667 : FifthStrict.CornerKernel.rawCheck f33667 t33667 c33667.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33667 : StrictCut c33667 := physical c33667 f33667 t33667 check33667
theorem check33668 : FifthStrict.CornerKernel.rawCheck f33668 t33668 c33668.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33668 : StrictCut c33668 := physical c33668 f33668 t33668 check33668
theorem check33672 : FifthStrict.CornerKernel.rawCheck f33672 t33672 c33672.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33672 : StrictCut c33672 := physical c33672 f33672 t33672 check33672
theorem check33675 : FifthStrict.CornerKernel.rawCheck f33675 t33675 c33675.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33675 : StrictCut c33675 := physical c33675 f33675 t33675 check33675
theorem check33679 : FifthStrict.CornerKernel.rawCheck f33679 t33679 c33679.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33679 : StrictCut c33679 := physical c33679 f33679 t33679 check33679
theorem check33694 : FifthStrict.CornerKernel.rawCheck f33694 t33694 c33694.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33694 : StrictCut c33694 := physical c33694 f33694 t33694 check33694
theorem check33695 : FifthStrict.CornerKernel.rawCheck f33695 t33695 c33695.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33695 : StrictCut c33695 := physical c33695 f33695 t33695 check33695
theorem check33709 : FifthStrict.CornerKernel.rawCheck f33709 t33709 c33709.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33709 : StrictCut c33709 := physical c33709 f33709 t33709 check33709
theorem check33713 : FifthStrict.CornerKernel.rawCheck f33713 t33713 c33713.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33713 : StrictCut c33713 := physical c33713 f33713 t33713 check33713
theorem check33722 : FifthStrict.CornerKernel.rawCheck f33722 t33722 c33722.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33722 : StrictCut c33722 := physical c33722 f33722 t33722 check33722
theorem check33727 : FifthStrict.CornerKernel.rawCheck f33727 t33727 c33727.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33727 : StrictCut c33727 := physical c33727 f33727 t33727 check33727
theorem check33735 : FifthStrict.CornerKernel.rawCheck f33735 t33735 c33735.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33735 : StrictCut c33735 := physical c33735 f33735 t33735 check33735
theorem check33736 : FifthStrict.CornerKernel.rawCheck f33736 t33736 c33736.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33736 : StrictCut c33736 := physical c33736 f33736 t33736 check33736
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33613
  · exact area33614
  · exact area33618
  · exact area33634
  · exact area33666
  · exact area33667
  · exact area33668
  · exact area33672
  · exact area33675
  · exact area33679
  · exact area33694
  · exact area33695
  · exact area33709
  · exact area33713
  · exact area33722
  · exact area33727
  · exact area33735
  · exact area33736
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0584
