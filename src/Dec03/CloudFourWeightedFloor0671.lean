import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0671
def c27651 : Cut := ⟨27651,[(66026219018932111,68384298269608258),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,18017991256084717),(-7534522176590841,-6458161865649292),(6799241983428195,7139204082599604),(-10763603109415486,-8618239567883660),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f27651 : AnnotatedLeaf := [⟨⟨9965970517320273,[0, 8, 2, 10, 3, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9240109295807638,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨17518932311835974,[0, 9, 2, 3, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨177635804539183,[0, 9, 8, 5, 3, 7, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35154946108424865,[5, 10, 3, 7, 12, 0, 9, 8]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t27651 : CornerProof.Search := .done
def c27681 : Cut := ⟨27681,[(9432317002704587,18864634005409174),(137947636164554584,139716195602561694),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(1076360310941548,2152720621883097),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-8159090380113836,0),(-4305441243766195,0)]⟩
def f27681 : AnnotatedLeaf := [⟨⟨1348091659786395,[8, 10, 1, 4, 7, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4209202274090642,[0, 2, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21080044316232512,[4, 0, 9, 8, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16468704822774853,[2, 3, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨28951550965043532,[8, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t27681 : CornerProof.Search := .done
def c27702 : Cut := ⟨27702,[(63668139768255964,66026219018932111),(148558992792597245,162707468296654125),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]⟩
def f27702 : AnnotatedLeaf := [⟨⟨29281398925207789,[0, 9, 8, 5, 10, 1, 6, 4]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11905433148860044,[0, 8, 5, 10, 1, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨12927671937668427,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8407673803334750,[0, 9, 8, 10, 1, 6, 4]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨9535416222856924,[0, 7, 2, 10, 1, 6, 12, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27702 : CornerProof.Search := .done
def c27703 : Cut := ⟨27703,[(63668139768255964,66026219018932111),(155633230544625685,159170349420639905),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-11839963420357035,-10763603109415486),(-17678029156913310,-10878787173485114),(-16721583671233964,-12916323731298583),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f27703 : AnnotatedLeaf := [⟨⟨9723880328323452,[8, 10, 1, 6, 12, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14551249492685767,[2, 10, 1, 11, 6, 4, 0, 7]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9776333428871810,[0, 8, 5, 10, 1, 6, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨33836439930722364,[0, 9, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4169690857324540,[0, 9, 2, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t27703 : CornerProof.Search := .done
def c27726 : Cut := ⟨27726,[(0,9432317002704587),(113187804032455044,120262041784483484),(0,14148475504056880),(-13598483966856393,-10878787173485114),(8610882487532388,9687242798473936),(-10878787173485114,-8159090380113836),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,4305441243766194)]⟩
def f27726 : AnnotatedLeaf := [⟨⟨217705519414270,[4, 0, 2, 5, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8011708252851195,[0, 2, 5, 10, 1, 11, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6443211146308731,[0, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4014056046046369,[4, 7, 9, 5, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨53370913073307369,[4, 7, 0, 8, 5, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27726 : CornerProof.Search := .done
def c27745 : Cut := ⟨27745,[(4716158501352293,9432317002704587),(116724922908469264,127336279536511924),(7074237752028440,8842797190035550),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(-10878787173485114,-5439393586742557),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f27745 : AnnotatedLeaf := [⟨⟨1635186624428852,[4, 12, 9, 10, 1, 11, 6]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13518257851900730,[4, 7, 0, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨34280615944575518,[0, 5, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨11661231331759793,[4, 12, 0, 8, 10, 1, 11, 6]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10962302285263041,[4, 7, 12, 9, 8, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t27745 : CornerProof.Search := .done
def c27773 : Cut := ⟨27773,[(9432317002704587,14148475504056880),(127336279536511924,141484755040568805),(7074237752028440,10611356628042660),(-1359848396685640,0),(4305441243766194,6458161865649291),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f27773 : AnnotatedLeaf := [⟨⟨18860348015328258,[9, 8, 5, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨5951220977085746,[9, 2, 1, 11, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14579598895706978,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨4169897518504034,[4, 12, 9, 8, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨28496528631302917,[9, 2, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩]
def t27773 : CornerProof.Search := .done
def c27780 : Cut := ⟨27780,[(9432317002704587,14148475504056880),(113187804032455044,134410517288540364),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(6458161865649291,8610882487532388),(-19037877553598949,-13598483966856393),(5250050729192854,12916323731298582),(-9518938776799475,-8159090380113836),(0,2152720621883097)]⟩
def f27780 : AnnotatedLeaf := [⟨⟨25791373619099553,[2, 1, 6, 4, 7, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11576435047536305,[9, 2, 5, 10, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩,⟨⟨3902260778454956,[2, 10, 1, 4, 7, 12]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20448805185217479,[2, 5, 1, 4, 7, 12]⟩,(.cut 2 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨10338719407619640,[9, 8, 1, 4, 12]⟩,.terminal⟩]
def t27780 : CornerProof.Search := .done
def c27788 : Cut := ⟨27788,[(16506554754733027,18864634005409174),(120262041784483484,134410517288540364),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(8610882487532388,10763603109415485),(-21757574346970227,-13598483966856393),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f27788 : AnnotatedLeaf := [⟨⟨4336983946816154,[2, 5, 10, 1, 4, 7, 12, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9978884371148519,[2, 5, 10, 1, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨7473058194324933,[2, 1, 11, 6, 4, 7, 12, 0]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16338997246057507,[2, 10, 1, 6, 4, 7, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal (.cut 0 2 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33929670279580820,[4, 7, 0, 8, 5, 1, 11, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t27788 : CornerProof.Search := .done
def c27806 : Cut := ⟨27806,[(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(0,14148475504056880),(1359848396685639,2719696793371278),(3229080932824645,3767261088295419),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,2152720621883097)]⟩
def f27806 : AnnotatedLeaf := [⟨⟨910591671742107,[0, 2, 3, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨3559070486161187,[0, 8, 3, 1, 6, 4, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9197520654417728,[0, 2, 3, 10, 1, 6, 4, 7]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩,⟨⟨2388681211953230,[4, 0, 2, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨56001730013653682,[0, 8, 5, 3, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩]
def t27806 : CornerProof.Search := .done
def c27838 : Cut := ⟨27838,[(14148475504056880,18864634005409174),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,5439393586742556),(6458161865649291,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]⟩
def f27838 : AnnotatedLeaf := [⟨⟨8119307814791059,[0, 9, 8, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨7314101383135738,[0, 9, 8, 10, 3, 1, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨41776259734533570,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14247557012556646,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨600368092910921,[0, 9, 2, 3, 1, 4, 12]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩]
def t27838 : CornerProof.Search := .done
def c27845 : Cut := ⟨27845,[(56593902016227524,66026219018932111),(205152894808824767,206921454246831877),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(679924198342819,1359848396685639),(-2152720621883098,0)]⟩
def f27845 : AnnotatedLeaf := [⟨⟨23891802828495370,[0, 9, 2, 1, 3, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12652312272790988,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15461468208872384,[0, 9, 2, 1, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨8692911843778848,[0, 7, 8, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11359098883990344,[0, 8, 1, 4, 12]⟩,.terminal⟩]
def t27845 : CornerProof.Search := .done
def c27854 : Cut := ⟨27854,[(58951981266903670,61310060517579817),(208247873825337209,208690013684838987),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6119317785085375),(-7534522176590841,-6458161865649292),(1529829446271343,1699810495857048),(-2152720621883098,-1076360310941549)]⟩
def f27854 : AnnotatedLeaf := [⟨⟨19864756767677813,[0, 9, 2, 10, 1, 3, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4782052945714818,[0, 8, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5116408973411632,[0, 9, 8, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17014430362104551,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25279944989019119,[0, 9, 2, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t27854 : CornerProof.Search := .done
def c27855 : Cut := ⟨27855,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(4421398595017775,5305678314021330),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(4759469388399736,5439393586742556),(-8610882487532389,-7534522176590841),(2039772595028458,2379734694199868),(-2152720621883098,-1614540466412324)]⟩
def f27855 : AnnotatedLeaf := [⟨⟨4671807925203087,[0, 2, 10, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8787884986487821,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6670991686473865,[0, 9, 7, 8, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩,⟨⟨33149004137460106,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18777905302303055,[0, 9, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t27855 : CornerProof.Search := .done
def c27859 : Cut := ⟨27859,[(61310060517579817,63668139768255964),(207805733965835432,208690013684838987),(3537118876014220,7074237752028440),(13598483966856391,14958332363542030),(-6458161865649292,-5381801554707744),(5439393586742556,6799241983428195),(-8610882487532389,-7534522176590841),(1359848396685639,1699810495857048),(-2152720621883098,-1076360310941549)]⟩
def f27859 : AnnotatedLeaf := [⟨⟨21370769737264611,[0, 9, 8, 1, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6192747223420249,[0, 2, 1, 3, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1567532612510237,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34766607199876211,[8, 1, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨8159937264856625,[0, 9, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t27859 : CornerProof.Search := .done
def c27861 : Cut := ⟨27861,[(61310060517579817,63668139768255964),(208247873825337209,208690013684838987),(4421398595017775,5305678314021330),(14278408165199210,15638256561884849),(-6458161865649292,-5381801554707744),(5439393586742556,5779355685913965),(-8610882487532389,-7534522176590841),(1869791545442753,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f27861 : AnnotatedLeaf := [⟨⟨21370769737264611,[0, 9, 8, 1, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨6192747223420249,[0, 2, 1, 3, 6, 12]⟩,.terminal⟩,⟨⟨1567532612510237,[0, 9, 2, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨34766607199876211,[8, 1, 6, 12, 0, 9, 7]⟩,(.rotate 1 .terminal)⟩,⟨⟨8159937264856625,[0, 9, 2, 10, 1, 6, 12]⟩,(.rotate 5 .terminal)⟩]
def t27861 : CornerProof.Search := .done
def c27889 : Cut := ⟨27889,[(64847179393594037,66026219018932111),(208690013684838987,212227132560853208),(5305678314021330,7074237752028440),(18697915454427537,19037877553598947),(-6458161865649292,-5381801554707744),(8839014578456653,10878787173485113),(-9486979612547788,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f27889 : AnnotatedLeaf := [⟨⟨23551556764890214,[0, 7, 8, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨7712820053839227,[0, 2, 10, 3, 6]⟩,.terminal⟩,⟨⟨3740754129608569,[0, 9, 8, 10, 3, 6]⟩,(.rotate 5 .terminal)⟩,⟨⟨27530431555303513,[0, 9, 2, 3, 6, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨9522031534286410,[0, 8, 3, 6, 12]⟩,.terminal⟩]
def t27889 : CornerProof.Search := .done
def c27893 : Cut := ⟨27893,[(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(12918559768513571,13598483966856391),(7534522176590839,8072702332061613),(12238635570170752,12918559768513571),(8610882487532388,9687242798473936),(1359848396685639,5439393586742556),(1076360310941548,3229080932824645)]⟩
def f27893 : AnnotatedLeaf := [⟨⟨6278732973838970,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8558904237917383,[0, 2, 10, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨8282593917478111,[0, 9, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩,⟨⟨2568277124419520,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨46369085784273949,[0, 9, 2, 8, 5, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 3 9 true (.side 5 true) (.cut 0 3 true (.side 5 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩]
def t27893 : CornerProof.Search := .done
def cuts : List Cut := [c27651,c27681,c27702,c27703,c27726,c27745,c27773,c27780,c27788,c27806,c27838,c27845,c27854,c27855,c27859,c27861,c27889,c27893]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f27651,t27651,c27651.box),(f27681,t27681,c27681.box),(f27702,t27702,c27702.box),(f27703,t27703,c27703.box),(f27726,t27726,c27726.box),(f27745,t27745,c27745.box),(f27773,t27773,c27773.box),(f27780,t27780,c27780.box),(f27788,t27788,c27788.box),(f27806,t27806,c27806.box),(f27838,t27838,c27838.box),(f27845,t27845,c27845.box),(f27854,t27854,c27854.box),(f27855,t27855,c27855.box),(f27859,t27859,c27859.box),(f27861,t27861,c27861.box),(f27889,t27889,c27889.box),(f27893,t27893,c27893.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check27651 : FifthStrict.CornerKernel.rawCheck f27651 t27651 c27651.box = true := check_of_batch batchCheckOK 0 rfl
theorem area27651 : StrictCut c27651 := physical c27651 f27651 t27651 check27651
theorem check27681 : FifthStrict.CornerKernel.rawCheck f27681 t27681 c27681.box = true := check_of_batch batchCheckOK 1 rfl
theorem area27681 : StrictCut c27681 := physical c27681 f27681 t27681 check27681
theorem check27702 : FifthStrict.CornerKernel.rawCheck f27702 t27702 c27702.box = true := check_of_batch batchCheckOK 2 rfl
theorem area27702 : StrictCut c27702 := physical c27702 f27702 t27702 check27702
theorem check27703 : FifthStrict.CornerKernel.rawCheck f27703 t27703 c27703.box = true := check_of_batch batchCheckOK 3 rfl
theorem area27703 : StrictCut c27703 := physical c27703 f27703 t27703 check27703
theorem check27726 : FifthStrict.CornerKernel.rawCheck f27726 t27726 c27726.box = true := check_of_batch batchCheckOK 4 rfl
theorem area27726 : StrictCut c27726 := physical c27726 f27726 t27726 check27726
theorem check27745 : FifthStrict.CornerKernel.rawCheck f27745 t27745 c27745.box = true := check_of_batch batchCheckOK 5 rfl
theorem area27745 : StrictCut c27745 := physical c27745 f27745 t27745 check27745
theorem check27773 : FifthStrict.CornerKernel.rawCheck f27773 t27773 c27773.box = true := check_of_batch batchCheckOK 6 rfl
theorem area27773 : StrictCut c27773 := physical c27773 f27773 t27773 check27773
theorem check27780 : FifthStrict.CornerKernel.rawCheck f27780 t27780 c27780.box = true := check_of_batch batchCheckOK 7 rfl
theorem area27780 : StrictCut c27780 := physical c27780 f27780 t27780 check27780
theorem check27788 : FifthStrict.CornerKernel.rawCheck f27788 t27788 c27788.box = true := check_of_batch batchCheckOK 8 rfl
theorem area27788 : StrictCut c27788 := physical c27788 f27788 t27788 check27788
theorem check27806 : FifthStrict.CornerKernel.rawCheck f27806 t27806 c27806.box = true := check_of_batch batchCheckOK 9 rfl
theorem area27806 : StrictCut c27806 := physical c27806 f27806 t27806 check27806
theorem check27838 : FifthStrict.CornerKernel.rawCheck f27838 t27838 c27838.box = true := check_of_batch batchCheckOK 10 rfl
theorem area27838 : StrictCut c27838 := physical c27838 f27838 t27838 check27838
theorem check27845 : FifthStrict.CornerKernel.rawCheck f27845 t27845 c27845.box = true := check_of_batch batchCheckOK 11 rfl
theorem area27845 : StrictCut c27845 := physical c27845 f27845 t27845 check27845
theorem check27854 : FifthStrict.CornerKernel.rawCheck f27854 t27854 c27854.box = true := check_of_batch batchCheckOK 12 rfl
theorem area27854 : StrictCut c27854 := physical c27854 f27854 t27854 check27854
theorem check27855 : FifthStrict.CornerKernel.rawCheck f27855 t27855 c27855.box = true := check_of_batch batchCheckOK 13 rfl
theorem area27855 : StrictCut c27855 := physical c27855 f27855 t27855 check27855
theorem check27859 : FifthStrict.CornerKernel.rawCheck f27859 t27859 c27859.box = true := check_of_batch batchCheckOK 14 rfl
theorem area27859 : StrictCut c27859 := physical c27859 f27859 t27859 check27859
theorem check27861 : FifthStrict.CornerKernel.rawCheck f27861 t27861 c27861.box = true := check_of_batch batchCheckOK 15 rfl
theorem area27861 : StrictCut c27861 := physical c27861 f27861 t27861 check27861
theorem check27889 : FifthStrict.CornerKernel.rawCheck f27889 t27889 c27889.box = true := check_of_batch batchCheckOK 16 rfl
theorem area27889 : StrictCut c27889 := physical c27889 f27889 t27889 check27889
theorem check27893 : FifthStrict.CornerKernel.rawCheck f27893 t27893 c27893.box = true := check_of_batch batchCheckOK 17 rfl
theorem area27893 : StrictCut c27893 := physical c27893 f27893 t27893 check27893
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area27651
  · exact area27681
  · exact area27702
  · exact area27703
  · exact area27726
  · exact area27745
  · exact area27773
  · exact area27780
  · exact area27788
  · exact area27806
  · exact area27838
  · exact area27845
  · exact area27854
  · exact area27855
  · exact area27859
  · exact area27861
  · exact area27889
  · exact area27893
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0671
