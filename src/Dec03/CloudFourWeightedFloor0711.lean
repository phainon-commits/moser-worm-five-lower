import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0711
def c5751 : Cut := ⟨5751,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5751 : AnnotatedLeaf := [⟨⟨6960415841075427,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨3798431549949996,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨7297767014729017,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨30833067874618395,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2887845065444073,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20280066692111026,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩]
def t5751 : CornerProof.Search := .done
theorem check5751 : FifthStrict.CornerKernel.rawCheck f5751 t5751 c5751.box = true := by decide +kernel
theorem area5751 : StrictCut c5751 := physical c5751 f5751 t5751 check5751
def c5762 : Cut := ⟨5762,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(5305678314021330,7074237752028440),(-12238635570170754,-10878787173485114),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5762 : AnnotatedLeaf := [⟨⟨6045287055964306,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨8105491851998197,[0, 9, 6, 2, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1072812195011120,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨13296504425301490,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨16618128349688295,[6, 2, 7, 10, 1, 8, 5, 12, 0, 9]⟩,.terminal⟩,⟨⟨26919370159964525,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 2 .terminal)⟩]
def t5762 : CornerProof.Search := .done
theorem check5762 : FifthStrict.CornerKernel.rawCheck f5762 t5762 c5762.box = true := by decide +kernel
theorem area5762 : StrictCut c5762 := physical c5762 f5762 t5762 check5762
def c5798 : Cut := ⟨5798,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(1768559438007110,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5798 : AnnotatedLeaf := [⟨⟨6960415841075427,[0, 6, 2, 10, 1, 8, 12]⟩,.terminal⟩,⟨⟨3798431549949996,[6, 2, 7, 10, 1, 8, 5, 4, 0]⟩,.terminal⟩,⟨⟨7297767014729017,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨30833067874618395,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2887845065444073,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨20280066692111026,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩]
def t5798 : CornerProof.Search := .done
theorem check5798 : FifthStrict.CornerKernel.rawCheck f5798 t5798 c5798.box = true := by decide +kernel
theorem area5798 : StrictCut c5798 := physical c5798 f5798 t5798 check5798
def c5835 : Cut := ⟨5835,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5835 : AnnotatedLeaf := [⟨⟨5153063158325906,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨450894198190140,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨6514051111193446,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1890545480992511,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17351483577606496,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40697556511619435,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5835 : CornerProof.Search := .done
theorem check5835 : FifthStrict.CornerKernel.rawCheck f5835 t5835 c5835.box = true := by decide +kernel
theorem area5835 : StrictCut c5835 := physical c5835 f5835 t5835 check5835
def c5836 : Cut := ⟨5836,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-9149062643003164),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5836 : AnnotatedLeaf := [⟨⟨5153063158325906,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨450894198190140,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6514051111193446,[0, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨1890545480992511,[0, 9, 6, 2, 7, 10, 1, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17351483577606496,[0, 9, 6, 2, 7, 10, 1, 11, 3, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨40697556511619435,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5836 : CornerProof.Search := .done
theorem check5836 : FifthStrict.CornerKernel.rawCheck f5836 t5836 c5836.box = true := by decide +kernel
theorem area5836 : StrictCut c5836 := physical c5836 f5836 t5836 check5836
def c6008 : Cut := ⟨6008,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7370289228835535,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6008 : AnnotatedLeaf := [⟨⟨9717823330525516,[0, 9, 6, 7, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨19423730784943441,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13947285754330889,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4802817062033551,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11288684286442759,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12877252819651778,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t6008 : CornerProof.Search := .done
theorem check6008 : FifthStrict.CornerKernel.rawCheck f6008 t6008 c6008.box = true := by decide +kernel
theorem area6008 : StrictCut c6008 := physical c6008 f6008 t6008 check6008
def c6013 : Cut := ⟨6013,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-12876921197726763,-11839963420357035),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6013 : AnnotatedLeaf := [⟨⟨9717823330525516,[0, 9, 6, 7, 1, 11, 4, 5, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19423730784943441,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13947285754330889,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4802817062033551,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11288684286442759,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12877252819651778,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6013 : CornerProof.Search := .done
theorem check6013 : FifthStrict.CornerKernel.rawCheck f6013 t6013 c6013.box = true := by decide +kernel
theorem area6013 : StrictCut c6013 := physical c6013 f6013 t6013 check6013
def c6021 : Cut := ⟨6021,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6021 : AnnotatedLeaf := [⟨⟨9717823330525516,[0, 9, 6, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19423730784943441,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13947285754330889,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4802817062033551,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11288684286442759,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12877252819651778,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t6021 : CornerProof.Search := .done
theorem check6021 : FifthStrict.CornerKernel.rawCheck f6021 t6021 c6021.box = true := by decide +kernel
theorem area6021 : StrictCut c6021 := physical c6021 f6021 t6021 check6021
def c6022 : Cut := ⟨6022,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,17678029156913308),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-3229080932824647,-2152720621883098)]⟩
def f6022 : AnnotatedLeaf := [⟨⟨9717823330525516,[0, 9, 6, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19423730784943441,[0, 9, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨13947285754330889,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4802817062033551,[0, 9, 6, 2, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨11288684286442759,[0, 9, 2, 10, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12877252819651778,[0, 9, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 3 8 true (.side 1 true) (.cut 0 2 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t6022 : CornerProof.Search := .done
theorem check6022 : FifthStrict.CornerKernel.rawCheck f6022 t6022 c6022.box = true := by decide +kernel
theorem area6022 : StrictCut c6022 := physical c6022 f6022 t6022 check6022
def c6026 : Cut := ⟨6026,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-8610882487532389,-7534522176590841),(6799241983428195,7479166181771014),(-9687242798473938,-8670840890955407),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f6026 : AnnotatedLeaf := [⟨⟨5608641316305978,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3611807929639880,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨13707120099005318,[2, 10, 3, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨22528920937716046,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7782836976884018,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18818266778376693,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t6026 : CornerProof.Search := .done
theorem check6026 : FifthStrict.CornerKernel.rawCheck f6026 t6026 c6026.box = true := by decide +kernel
theorem area6026 : StrictCut c6026 := physical c6026 f6026 t6026 check6026
def c6029 : Cut := ⟨6029,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(3537118876014220,5305678314021330),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f6029 : AnnotatedLeaf := [⟨⟨5608641316305978,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨3611807929639880,[0, 2, 10, 3, 6, 12]⟩,.terminal⟩,⟨⟨13707120099005318,[2, 10, 3, 6, 12, 0, 9]⟩,(.rotate 3 .terminal)⟩,⟨⟨22528920937716046,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7782836976884018,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18818266778376693,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.rotate 6 .terminal)⟩]
def t6029 : CornerProof.Search := .done
theorem check6029 : FifthStrict.CornerKernel.rawCheck f6029 t6029 c6029.box = true := by decide +kernel
theorem area6029 : StrictCut c6029 := physical c6029 f6029 t6029 check6029
def c6036 : Cut := ⟨6036,[(63668139768255964,66026219018932111),(207805733965835432,208690013684838987),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,7479166181771014),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-2152720621883098,-1883630544147711)]⟩
def f6036 : AnnotatedLeaf := [⟨⟨5608641316305978,[0, 9, 8, 1, 11, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3611807929639880,[0, 2, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13707120099005318,[2, 10, 3, 6, 12, 0, 9]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨22528920937716046,[0, 9, 7, 8, 10, 1, 11, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7782836976884018,[0, 9, 7, 8, 1, 6, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨18818266778376693,[0, 9, 7, 8, 10, 3, 6, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t6036 : CornerProof.Search := .done
theorem check6036 : FifthStrict.CornerKernel.rawCheck f6036 t6036 c6036.box = true := by decide +kernel
theorem area6036 : StrictCut c6036 := physical c6036 f6036 t6036 check6036
def c6068 : Cut := ⟨6068,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f6068 : AnnotatedLeaf := [⟨⟨2101644613961944,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12544396874404748,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨14139675985642763,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7243369072367355,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8370409434750817,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨27658098056800305,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t6068 : CornerProof.Search := .done
theorem check6068 : FifthStrict.CornerKernel.rawCheck f6068 t6068 c6068.box = true := by decide +kernel
theorem area6068 : StrictCut c6068 := physical c6068 f6068 t6068 check6068
def c6079 : Cut := ⟨6079,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-6996342021120067,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f6079 : AnnotatedLeaf := [⟨⟨15094032212505808,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10816512705691039,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨876938038014759,[6, 2, 10, 1, 8, 4, 12, 0]⟩,.terminal⟩,⟨⟨12858433177510102,[0, 6, 2, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨15582581115304439,[0, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16829096788901786,[0, 6, 2, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t6079 : CornerProof.Search := .done
theorem check6079 : FifthStrict.CornerKernel.rawCheck f6079 t6079 c6079.box = true := by decide +kernel
theorem area6079 : StrictCut c6079 := physical c6079 f6079 t6079 check6079
def c6193 : Cut := ⟨6193,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]⟩
def f6193 : AnnotatedLeaf := [⟨⟨5658283089925041,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨21563307167064873,[0, 6, 2, 7, 1, 11, 8, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2707811616518474,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1710815322480520,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33267686237550987,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨7149690604388038,[0, 9, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t6193 : CornerProof.Search := .done
theorem check6193 : FifthStrict.CornerKernel.rawCheck f6193 t6193 c6193.box = true := by decide +kernel
theorem area6193 : StrictCut c6193 := physical c6193 f6193 t6193 check6193
def c6259 : Cut := ⟨6259,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-21757574346970227,-16318180760227671),(12916323731298582,17221764975064777),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6259 : AnnotatedLeaf := [⟨⟨3666086249151950,[2, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨18448557277396885,[5, 0, 2, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨137622150472314,[4, 6, 0, 2, 10, 1]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨19060072968947365,[4, 6, 0, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11551384224943968,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨19193871167015451,[5, 9, 7, 1, 11, 8]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t6259 : CornerProof.Search := .done
theorem check6259 : FifthStrict.CornerKernel.rawCheck f6259 t6259 c6259.box = true := by decide +kernel
theorem area6259 : StrictCut c6259 := physical c6259 f6259 t6259 check6259
def c6261 : Cut := ⟨6261,[(16506554754733027,18864634005409174),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(8610882487532388,10763603109415485),(-16318180760227671,-10878787173485114),(12916323731298582,15885010857124309),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f6261 : AnnotatedLeaf := [⟨⟨6007843179897939,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨44783722547410,[4, 6, 2, 1, 11]⟩,.terminal⟩,⟨⟨2858015302578722,[4, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13269469110055462,[2, 7, 10, 1, 4, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨26532901451067282,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨23344581271781118,[9, 7, 1, 11, 8, 5]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t6261 : CornerProof.Search := .done
theorem check6261 : FifthStrict.CornerKernel.rawCheck f6261 t6261 c6261.box = true := by decide +kernel
theorem area6261 : StrictCut c6261 := physical c6261 f6261 t6261 check6261
def c6299 : Cut := ⟨6299,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,7074237752028440),(10878787173485113,12238635570170752),(-6996342021120067,-6458161865649292),(4079545190056917,5439393586742556),(-7534522176590841,-6458161865649292),(0,2719696793371278),(-3229080932824647,0)]⟩
def f6299 : AnnotatedLeaf := [⟨⟨2434110570632788,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨6693732696193273,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨25088121307341935,[0, 9, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10265190819518303,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6165374567250620,[0, 9, 6, 2, 10, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨21411064076991014,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t6299 : CornerProof.Search := .done
theorem check6299 : FifthStrict.CornerKernel.rawCheck f6299 t6299 c6299.box = true := by decide +kernel
theorem area6299 : StrictCut c6299 := physical c6299 f6299 t6299 check6299
def cuts : List Cut := [c5751,c5762,c5798,c5835,c5836,c6008,c6013,c6021,c6022,c6026,c6029,c6036,c6068,c6079,c6193,c6259,c6261,c6299]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5751
  · exact area5762
  · exact area5798
  · exact area5835
  · exact area5836
  · exact area6008
  · exact area6013
  · exact area6021
  · exact area6022
  · exact area6026
  · exact area6029
  · exact area6036
  · exact area6068
  · exact area6079
  · exact area6193
  · exact area6259
  · exact area6261
  · exact area6299
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0711
