import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0436
def c6634 : Cut := ⟨6634,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6634 : AnnotatedLeaf := [⟨⟨22836465680902357,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨6201135454134951,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨32016527284687854,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11003465618202772,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6634 : CornerProof.Search := .done
def c6636 : Cut := ⟨6636,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6636 : AnnotatedLeaf := [⟨⟨22836465680902357,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6201135454134951,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨32016527284687854,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11003465618202772,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t6636 : CornerProof.Search := .done
def c6638 : Cut := ⟨6638,[(71921417145622478,73100456770960552),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-9149062643003164),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f6638 : AnnotatedLeaf := [⟨⟨22836465680902357,[0, 9, 6, 2, 7, 10, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨6201135454134951,[0, 9, 6, 2, 7, 10, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨32016527284687854,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨11003465618202772,[0, 9, 6, 2, 7, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6638 : CornerProof.Search := .done
def c6647 : Cut := ⟨6647,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-5447863956921715),(0,2719696793371278),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6647 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6647 : CornerProof.Search := .done
def c6650 : Cut := ⟨6650,[(56593902016227524,66026219018932111),(308613621932240706,309497901651244261),(0,7074237752028440),(10878787173485113,13598483966856391),(-8610882487532389,-4305441243766195),(2719696793371278,5439393586742556),(-12916323731298583,-12378143575827809),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6650 : AnnotatedLeaf := [⟨⟨14282462359626965,[7, 10, 1, 5, 12, 0, 6]⟩,(.rotate 6 .terminal)⟩,⟨⟨1240246229323966,[0, 9, 7, 10, 1, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨30622775609863385,[0, 7, 10, 1, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨25912109839113618,[0, 9, 7, 1, 5, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩]
def t6650 : CornerProof.Search := .done
def c6662 : Cut := ⟨6662,[(66026219018932111,75458536021636699),(307729342213237151,309497901651244261),(7074237752028440,14148475504056880),(13598483966856391,16318180760227669),(-8610882487532389,-4305441243766195),(0,5439393586742556),(-12916323731298583,-10763603109415486),(0,5439393586742556),(-4305441243766195,0)]⟩
def f6662 : AnnotatedLeaf := [⟨⟨50865077206081959,[0, 6, 7, 2, 1, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨8092129267494892,[0, 9, 6, 7, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨8084871482515461,[0, 6, 7, 2, 11, 5]⟩,(.rotate 5 .terminal)⟩,⟨⟨5015516081835622,[0, 9, 6, 7, 2, 1, 5]⟩,(.rotate 6 .terminal)⟩]
def t6662 : CornerProof.Search := .done
def c6674 : Cut := ⟨6674,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12918559768513574),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9514195765815912),(-2719696793371279,-1359848396685640),(-4177609630791030,-2152720621883098)]⟩
def f6674 : AnnotatedLeaf := [⟨⟨9475452919517510,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12098274834945851,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨11330744725139577,[0, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨39153121558324996,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t6674 : CornerProof.Search := .done
def c6690 : Cut := ⟨6690,[(70742377520284405,71921417145622478),(346195509989891795,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-13258521867684984),(-9418152720738551,-9149062643003164),(-14958332363542032,-13598483966856393),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6690 : AnnotatedLeaf := [⟨⟨3817942440591968,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15887831783703536,[6, 2, 7, 10, 1, 4, 0, 9]⟩,(.rotate 5 .terminal)⟩,⟨⟨19597987304491648,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32753832509140781,[0, 9, 6, 2, 10, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t6690 : CornerProof.Search := .done
def c6720 : Cut := ⟨6720,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6720 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6720 : CornerProof.Search := .done
def c6724 : Cut := ⟨6724,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6724 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6724 : CornerProof.Search := .done
def c6725 : Cut := ⟨6725,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6725 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6725 : CornerProof.Search := .done
def c6727 : Cut := ⟨6727,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(0,3537118876014220),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f6727 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6727 : CornerProof.Search := .done
def c6729 : Cut := ⟨6729,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6729 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6729 : CornerProof.Search := .done
def c6735 : Cut := ⟨6735,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f6735 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t6735 : CornerProof.Search := .done
def c6737 : Cut := ⟨6737,[(66026219018932111,68384298269608258),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(-2719696793371279,0),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-9687242798473938,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6737 : AnnotatedLeaf := [⟨⟨10291137101806698,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23886319389704271,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33718645686202746,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨4161491860214219,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6737 : CornerProof.Search := .done
def c6760 : Cut := ⟨6760,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f6760 : AnnotatedLeaf := [⟨⟨4435479476443582,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7727706136248327,[9, 6, 2, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨40029201173345044,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19865207251890982,[0, 6, 2, 7, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t6760 : CornerProof.Search := .done
def c6761 : Cut := ⟨6761,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f6761 : AnnotatedLeaf := [⟨⟨3843124836508025,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨20207247933427209,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨2922327935952702,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨45084893332039999,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t6761 : CornerProof.Search := .done
def c6776 : Cut := ⟨6776,[(69563337894946331,70742377520284405),(343100530973379353,344869090411386463),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-7534522176590841,-6996342021120067),(-11558711371827934,-10878787173485114),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f6776 : AnnotatedLeaf := [⟨⟨28685340380823494,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28033315856071445,[6, 2, 7, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨7911356587984220,[0, 6, 2, 7, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨7427581213048774,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t6776 : CornerProof.Search := .done
def cuts : List Cut := [c6634,c6636,c6638,c6647,c6650,c6662,c6674,c6690,c6720,c6724,c6725,c6727,c6729,c6735,c6737,c6760,c6761,c6776]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f6634,t6634,c6634.box),(f6636,t6636,c6636.box),(f6638,t6638,c6638.box),(f6647,t6647,c6647.box),(f6650,t6650,c6650.box),(f6662,t6662,c6662.box),(f6674,t6674,c6674.box),(f6690,t6690,c6690.box),(f6720,t6720,c6720.box),(f6724,t6724,c6724.box),(f6725,t6725,c6725.box),(f6727,t6727,c6727.box),(f6729,t6729,c6729.box),(f6735,t6735,c6735.box),(f6737,t6737,c6737.box),(f6760,t6760,c6760.box),(f6761,t6761,c6761.box),(f6776,t6776,c6776.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check6634 : FifthStrict.CornerKernel.rawCheck f6634 t6634 c6634.box = true := check_of_batch batchCheckOK 0 rfl
theorem area6634 : StrictCut c6634 := physical c6634 f6634 t6634 check6634
theorem check6636 : FifthStrict.CornerKernel.rawCheck f6636 t6636 c6636.box = true := check_of_batch batchCheckOK 1 rfl
theorem area6636 : StrictCut c6636 := physical c6636 f6636 t6636 check6636
theorem check6638 : FifthStrict.CornerKernel.rawCheck f6638 t6638 c6638.box = true := check_of_batch batchCheckOK 2 rfl
theorem area6638 : StrictCut c6638 := physical c6638 f6638 t6638 check6638
theorem check6647 : FifthStrict.CornerKernel.rawCheck f6647 t6647 c6647.box = true := check_of_batch batchCheckOK 3 rfl
theorem area6647 : StrictCut c6647 := physical c6647 f6647 t6647 check6647
theorem check6650 : FifthStrict.CornerKernel.rawCheck f6650 t6650 c6650.box = true := check_of_batch batchCheckOK 4 rfl
theorem area6650 : StrictCut c6650 := physical c6650 f6650 t6650 check6650
theorem check6662 : FifthStrict.CornerKernel.rawCheck f6662 t6662 c6662.box = true := check_of_batch batchCheckOK 5 rfl
theorem area6662 : StrictCut c6662 := physical c6662 f6662 t6662 check6662
theorem check6674 : FifthStrict.CornerKernel.rawCheck f6674 t6674 c6674.box = true := check_of_batch batchCheckOK 6 rfl
theorem area6674 : StrictCut c6674 := physical c6674 f6674 t6674 check6674
theorem check6690 : FifthStrict.CornerKernel.rawCheck f6690 t6690 c6690.box = true := check_of_batch batchCheckOK 7 rfl
theorem area6690 : StrictCut c6690 := physical c6690 f6690 t6690 check6690
theorem check6720 : FifthStrict.CornerKernel.rawCheck f6720 t6720 c6720.box = true := check_of_batch batchCheckOK 8 rfl
theorem area6720 : StrictCut c6720 := physical c6720 f6720 t6720 check6720
theorem check6724 : FifthStrict.CornerKernel.rawCheck f6724 t6724 c6724.box = true := check_of_batch batchCheckOK 9 rfl
theorem area6724 : StrictCut c6724 := physical c6724 f6724 t6724 check6724
theorem check6725 : FifthStrict.CornerKernel.rawCheck f6725 t6725 c6725.box = true := check_of_batch batchCheckOK 10 rfl
theorem area6725 : StrictCut c6725 := physical c6725 f6725 t6725 check6725
theorem check6727 : FifthStrict.CornerKernel.rawCheck f6727 t6727 c6727.box = true := check_of_batch batchCheckOK 11 rfl
theorem area6727 : StrictCut c6727 := physical c6727 f6727 t6727 check6727
theorem check6729 : FifthStrict.CornerKernel.rawCheck f6729 t6729 c6729.box = true := check_of_batch batchCheckOK 12 rfl
theorem area6729 : StrictCut c6729 := physical c6729 f6729 t6729 check6729
theorem check6735 : FifthStrict.CornerKernel.rawCheck f6735 t6735 c6735.box = true := check_of_batch batchCheckOK 13 rfl
theorem area6735 : StrictCut c6735 := physical c6735 f6735 t6735 check6735
theorem check6737 : FifthStrict.CornerKernel.rawCheck f6737 t6737 c6737.box = true := check_of_batch batchCheckOK 14 rfl
theorem area6737 : StrictCut c6737 := physical c6737 f6737 t6737 check6737
theorem check6760 : FifthStrict.CornerKernel.rawCheck f6760 t6760 c6760.box = true := check_of_batch batchCheckOK 15 rfl
theorem area6760 : StrictCut c6760 := physical c6760 f6760 t6760 check6760
theorem check6761 : FifthStrict.CornerKernel.rawCheck f6761 t6761 c6761.box = true := check_of_batch batchCheckOK 16 rfl
theorem area6761 : StrictCut c6761 := physical c6761 f6761 t6761 check6761
theorem check6776 : FifthStrict.CornerKernel.rawCheck f6776 t6776 c6776.box = true := check_of_batch batchCheckOK 17 rfl
theorem area6776 : StrictCut c6776 := physical c6776 f6776 t6776 check6776
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area6634
  · exact area6636
  · exact area6638
  · exact area6647
  · exact area6650
  · exact area6662
  · exact area6674
  · exact area6690
  · exact area6720
  · exact area6724
  · exact area6725
  · exact area6727
  · exact area6729
  · exact area6735
  · exact area6737
  · exact area6760
  · exact area6761
  · exact area6776
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0436
