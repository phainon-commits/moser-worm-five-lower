import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0488
def c16703 : Cut := ⟨16703,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16703 : AnnotatedLeaf := [⟨⟨9519003808778093,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24474158828739818,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4664242449618049,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨33400188950791974,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t16703 : CornerProof.Search := .done
def c16712 : Cut := ⟨16712,[(71921417145622478,73100456770960552),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-10225422953944712,-9687242798473938),(-5439393586742557,0),(-3229080932824647,-1076360310941549)]⟩
def f16712 : AnnotatedLeaf := [⟨⟨20441401463154059,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19687394762308853,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2694631271054808,[0, 9, 6, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29234166541410214,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16712 : CornerProof.Search := .done
def c16716 : Cut := ⟨16716,[(73100456770960552,74279496396298625),(344869090411386463,345753370130390018),(1768559438007110,7074237752028440),(-11558711371827934,-11218749272656524),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10225422953944712,-9687242798473938),(-4079545190056918,0),(-3229080932824647,-1076360310941549)]⟩
def f16716 : AnnotatedLeaf := [⟨⟨23389117090926174,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1747457111741150,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨733338204974524,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨46187681630286086,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t16716 : CornerProof.Search := .done
def c16720 : Cut := ⟨16720,[(70742377520284405,71921417145622478),(346637649849393573,348406209287400683),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16720 : AnnotatedLeaf := [⟨⟨22433046390389170,[4, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18469972541253645,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12576812042563492,[4, 0, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18577763063721627,[4, 0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 3 8 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t16720 : CornerProof.Search := .done
def c16722 : Cut := ⟨16722,[(70742377520284405,75458536021636699),(348406209287400683,350174768725407793),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-10763603109415486),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f16722 : AnnotatedLeaf := [⟨⟨2356287288207915,[0, 9, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17317806578990258,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨41768362510457389,[2, 7, 10, 1, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10615137660272371,[4, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t16722 : CornerProof.Search := .done
def c16734 : Cut := ⟨16734,[(71921417145622478,73100456770960552),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-19037877553598949,-18357953355256130),(-9687242798473938,-9149062643003164),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16734 : AnnotatedLeaf := [⟨⟨18401667130320765,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26553069533460103,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨11862717539366831,[4, 0, 6, 2, 7, 10, 1, 12]⟩,(.cut 2 4 true (.side 2 true) .terminal (.cut 3 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨15240139834780234,[2, 7, 1, 8, 5, 4, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t16734 : CornerProof.Search := .done
def c16736 : Cut := ⟨16736,[(73100456770960552,74279496396298625),(346637649849393573,347521929568397128),(3537118876014220,10611356628042660),(-17678029156913310,-16998104958570491),(-9687242798473938,-9149062643003164),(-16318180760227671,-10878787173485114),(-11839963420357035,-11301783264886261),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16736 : AnnotatedLeaf := [⟨⟨35891543731453155,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨3946921711049433,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16652129013665467,[4, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15566999581759879,[0, 9, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t16736 : CornerProof.Search := .done
def c16737 : Cut := ⟨16737,[(73100456770960552,74279496396298625),(347521929568397128,348406209287400683),(3537118876014220,10611356628042660),(-18357953355256130,-17678029156913310),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16737 : AnnotatedLeaf := [⟨⟨14282998612241795,[2, 7, 10, 1, 3, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1930429645632334,[4, 0, 9, 6, 2, 7, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29305096362043854,[4, 0, 9, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨26539069418009950,[4, 0, 9, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 2 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t16737 : CornerProof.Search := .done
def c16738 : Cut := ⟨16738,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16738 : AnnotatedLeaf := [⟨⟨23882454652705641,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13868882970787477,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11197571770948757,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23108684643486059,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16738 : CornerProof.Search := .done
def c16739 : Cut := ⟨16739,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-14958332363542032,-14278408165199213),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16739 : AnnotatedLeaf := [⟨⟨23882454652705641,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨13868882970787477,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11197571770948757,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23108684643486059,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16739 : CornerProof.Search := .done
def c16743 : Cut := ⟨16743,[(74279496396298625,75458536021636699),(348406209287400683,349290489006404238),(3537118876014220,14148475504056880),(-19037877553598949,-18357953355256130),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,0),(-4305441243766195,-2152720621883098)]⟩
def f16743 : AnnotatedLeaf := [⟨⟨2044732299166958,[4, 9, 6, 2, 7, 1, 11, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1460680856376443,[4, 9, 6, 2, 7, 1, 3]⟩,(.rotate 4 .terminal)⟩,⟨⟨21265473272238976,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 12]⟩,(.cut 3 9 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨47286707610145557,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 1 true) .terminal .terminal))⟩]
def t16743 : CornerProof.Search := .done
def c16749 : Cut := ⟨16749,[(68384298269608258,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f16749 : AnnotatedLeaf := [⟨⟨8184133204288182,[6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12357164367611635,[0, 6, 2, 7, 1, 4]⟩,.terminal⟩,⟨⟨7831361994078203,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨43684934471949914,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t16749 : CornerProof.Search := .done
def c16795 : Cut := ⟨16795,[(70742377520284405,73100456770960552),(345532300200639129,345753370130390018),(5305678314021330,7074237752028440),(-13598483966856393,-12918559768513574),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-9956332876209325,-9687242798473938),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f16795 : AnnotatedLeaf := [⟨⟨29194022174907774,[6, 2, 7, 1, 11, 5, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨7420806646287704,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 3 .terminal)⟩,⟨⟨22594571147963200,[6, 2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨12848194068769256,[6, 2, 7, 10, 1, 3, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t16795 : CornerProof.Search := .done
def c16797 : Cut := ⟨16797,[(73100456770960552,74279496396298625),(348406209287400683,349290489006404238),(3537118876014220,10611356628042660),(-13598483966856393,-12918559768513574),(-9149062643003164,-8610882487532389),(-13598483966856393,-10878787173485114),(-11301783264886261,-10763603109415486),(-4079545190056918,0),(-4305441243766195,-2152720621883098)]⟩
def f16797 : AnnotatedLeaf := [⟨⟨27044284926546344,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨4324844548075912,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17869915521576243,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22818549041729435,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16797 : CornerProof.Search := .done
def c16817 : Cut := ⟨16817,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-10281275515659450,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f16817 : AnnotatedLeaf := [⟨⟨35798331324842385,[2, 10, 1, 11, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18572773021854669,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨15483221964166870,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2203267727064010,[2, 10, 1, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩]
def t16817 : CornerProof.Search := .done
def c16821 : Cut := ⟨16821,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-10236467221382905,-8610882487532389),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2339374290023303)]⟩
def f16821 : AnnotatedLeaf := [⟨⟨20286825385921341,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨10409498545485428,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨28127576916848250,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨13233693189672915,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t16821 : CornerProof.Search := .done
def c16892 : Cut := ⟨16892,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16892 : AnnotatedLeaf := [⟨⟨12566532462890041,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨5242921134665960,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨40990096107369840,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13258044333002093,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16892 : CornerProof.Search := .done
def c16897 : Cut := ⟨16897,[(68384298269608258,70742377520284405),(342216251254375798,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8072702332061615,-7534522176590841),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f16897 : AnnotatedLeaf := [⟨⟨12566532462890041,[0, 9, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5242921134665960,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨40990096107369840,[0, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨13258044333002093,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t16897 : CornerProof.Search := .done
def cuts : List Cut := [c16703,c16712,c16716,c16720,c16722,c16734,c16736,c16737,c16738,c16739,c16743,c16749,c16795,c16797,c16817,c16821,c16892,c16897]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f16703,t16703,c16703.box),(f16712,t16712,c16712.box),(f16716,t16716,c16716.box),(f16720,t16720,c16720.box),(f16722,t16722,c16722.box),(f16734,t16734,c16734.box),(f16736,t16736,c16736.box),(f16737,t16737,c16737.box),(f16738,t16738,c16738.box),(f16739,t16739,c16739.box),(f16743,t16743,c16743.box),(f16749,t16749,c16749.box),(f16795,t16795,c16795.box),(f16797,t16797,c16797.box),(f16817,t16817,c16817.box),(f16821,t16821,c16821.box),(f16892,t16892,c16892.box),(f16897,t16897,c16897.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check16703 : FifthStrict.CornerKernel.rawCheck f16703 t16703 c16703.box = true := check_of_batch batchCheckOK 0 rfl
theorem area16703 : StrictCut c16703 := physical c16703 f16703 t16703 check16703
theorem check16712 : FifthStrict.CornerKernel.rawCheck f16712 t16712 c16712.box = true := check_of_batch batchCheckOK 1 rfl
theorem area16712 : StrictCut c16712 := physical c16712 f16712 t16712 check16712
theorem check16716 : FifthStrict.CornerKernel.rawCheck f16716 t16716 c16716.box = true := check_of_batch batchCheckOK 2 rfl
theorem area16716 : StrictCut c16716 := physical c16716 f16716 t16716 check16716
theorem check16720 : FifthStrict.CornerKernel.rawCheck f16720 t16720 c16720.box = true := check_of_batch batchCheckOK 3 rfl
theorem area16720 : StrictCut c16720 := physical c16720 f16720 t16720 check16720
theorem check16722 : FifthStrict.CornerKernel.rawCheck f16722 t16722 c16722.box = true := check_of_batch batchCheckOK 4 rfl
theorem area16722 : StrictCut c16722 := physical c16722 f16722 t16722 check16722
theorem check16734 : FifthStrict.CornerKernel.rawCheck f16734 t16734 c16734.box = true := check_of_batch batchCheckOK 5 rfl
theorem area16734 : StrictCut c16734 := physical c16734 f16734 t16734 check16734
theorem check16736 : FifthStrict.CornerKernel.rawCheck f16736 t16736 c16736.box = true := check_of_batch batchCheckOK 6 rfl
theorem area16736 : StrictCut c16736 := physical c16736 f16736 t16736 check16736
theorem check16737 : FifthStrict.CornerKernel.rawCheck f16737 t16737 c16737.box = true := check_of_batch batchCheckOK 7 rfl
theorem area16737 : StrictCut c16737 := physical c16737 f16737 t16737 check16737
theorem check16738 : FifthStrict.CornerKernel.rawCheck f16738 t16738 c16738.box = true := check_of_batch batchCheckOK 8 rfl
theorem area16738 : StrictCut c16738 := physical c16738 f16738 t16738 check16738
theorem check16739 : FifthStrict.CornerKernel.rawCheck f16739 t16739 c16739.box = true := check_of_batch batchCheckOK 9 rfl
theorem area16739 : StrictCut c16739 := physical c16739 f16739 t16739 check16739
theorem check16743 : FifthStrict.CornerKernel.rawCheck f16743 t16743 c16743.box = true := check_of_batch batchCheckOK 10 rfl
theorem area16743 : StrictCut c16743 := physical c16743 f16743 t16743 check16743
theorem check16749 : FifthStrict.CornerKernel.rawCheck f16749 t16749 c16749.box = true := check_of_batch batchCheckOK 11 rfl
theorem area16749 : StrictCut c16749 := physical c16749 f16749 t16749 check16749
theorem check16795 : FifthStrict.CornerKernel.rawCheck f16795 t16795 c16795.box = true := check_of_batch batchCheckOK 12 rfl
theorem area16795 : StrictCut c16795 := physical c16795 f16795 t16795 check16795
theorem check16797 : FifthStrict.CornerKernel.rawCheck f16797 t16797 c16797.box = true := check_of_batch batchCheckOK 13 rfl
theorem area16797 : StrictCut c16797 := physical c16797 f16797 t16797 check16797
theorem check16817 : FifthStrict.CornerKernel.rawCheck f16817 t16817 c16817.box = true := check_of_batch batchCheckOK 14 rfl
theorem area16817 : StrictCut c16817 := physical c16817 f16817 t16817 check16817
theorem check16821 : FifthStrict.CornerKernel.rawCheck f16821 t16821 c16821.box = true := check_of_batch batchCheckOK 15 rfl
theorem area16821 : StrictCut c16821 := physical c16821 f16821 t16821 check16821
theorem check16892 : FifthStrict.CornerKernel.rawCheck f16892 t16892 c16892.box = true := check_of_batch batchCheckOK 16 rfl
theorem area16892 : StrictCut c16892 := physical c16892 f16892 t16892 check16892
theorem check16897 : FifthStrict.CornerKernel.rawCheck f16897 t16897 c16897.box = true := check_of_batch batchCheckOK 17 rfl
theorem area16897 : StrictCut c16897 := physical c16897 f16897 t16897 check16897
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area16703
  · exact area16712
  · exact area16716
  · exact area16720
  · exact area16722
  · exact area16734
  · exact area16736
  · exact area16737
  · exact area16738
  · exact area16739
  · exact area16743
  · exact area16749
  · exact area16795
  · exact area16797
  · exact area16817
  · exact area16821
  · exact area16892
  · exact area16897
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0488
