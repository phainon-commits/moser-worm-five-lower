import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0250
def c9662 : Cut := ⟨9662,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9662 : AnnotatedLeaf := [⟨⟨7935818547957209,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨35543867822288918,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28577907667681807,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t9662 : CornerProof.Search := .done
def c9663 : Cut := ⟨9663,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9663 : AnnotatedLeaf := [⟨⟨7935818547957209,[0, 9, 2, 7, 1, 3, 4]⟩,.terminal⟩,⟨⟨35543867822288918,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28577907667681807,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9663 : CornerProof.Search := .done
def c9665 : Cut := ⟨9665,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(10878787173485113,13598483966856391),(-6458161865649292,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f9665 : AnnotatedLeaf := [⟨⟨9609447546453144,[0, 9, 2, 1, 11, 4, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14311247567005266,[0, 9, 2, 1, 3, 8, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨48136898924469524,[0, 9, 6, 2, 7, 1, 11, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t9665 : CornerProof.Search := .done
def c9680 : Cut := ⟨9680,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9248268656170820),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9680 : AnnotatedLeaf := [⟨⟨5302557013600622,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨41962806655282219,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24792230369045093,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9680 : CornerProof.Search := .done
def c9683 : Cut := ⟨9683,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8780594694738337),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f9683 : AnnotatedLeaf := [⟨⟨3619224886239990,[9, 6, 2, 1, 11, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨1714928152064608,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨66723440999623337,[9, 6, 2, 7, 1, 5, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t9683 : CornerProof.Search := .done
def c9688 : Cut := ⟨9688,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f9688 : AnnotatedLeaf := [⟨⟨14868466548931493,[6, 2, 10, 1, 5, 4, 0]⟩,.terminal⟩,⟨⟨15876650935360159,[0, 6, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨41312476553636283,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t9688 : CornerProof.Search := .done
def c9696 : Cut := ⟨9696,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9422163086134730),(-2719696793371279,0),(-3875700561563098,-2152720621883098)]⟩
def f9696 : AnnotatedLeaf := [⟨⟨29073395744875649,[0, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨3111838687696512,[4, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨39872359605355773,[6, 2, 7, 10, 1, 11, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t9696 : CornerProof.Search := .done
def c9701 : Cut := ⟨9701,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9701 : AnnotatedLeaf := [⟨⟨23855556273427223,[2, 7, 10, 1, 5, 4, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4990434351576010,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨43211603412924702,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9701 : CornerProof.Search := .done
def c9709 : Cut := ⟨9709,[(70742377520284405,73100456770960552),(346195509989891795,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9418152720738551,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8655631694581822),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f9709 : AnnotatedLeaf := [⟨⟨28085934545023355,[4, 9, 6, 2, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29621322410515994,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨14350337082388585,[4, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t9709 : CornerProof.Search := .done
def c9715 : Cut := ⟨9715,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f9715 : AnnotatedLeaf := [⟨⟨40382546466406723,[6, 2, 10, 1, 11, 5, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨4926851379115289,[6, 2, 1, 11, 12, 4, 0]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26748196192405923,[6, 2, 7, 10, 1, 8, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t9715 : CornerProof.Search := .done
def c9719 : Cut := ⟨9719,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8523510493033580,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,-869182478291519)]⟩
def f9719 : AnnotatedLeaf := [⟨⟨24645247768337456,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨24015762066366936,[4, 0, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨23396584203223542,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t9719 : CornerProof.Search := .done
def c9724 : Cut := ⟨9724,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2377333509986543)]⟩
def f9724 : AnnotatedLeaf := [⟨⟨12338982219023233,[4, 0, 9, 6, 2, 1, 11, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8794298607972470,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50924313210932232,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t9724 : CornerProof.Search := .done
def c9725 : Cut := ⟨9725,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-7803612254326228,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8879972565267777),(-5439393586742557,-4079545190056918),(-6458161865649292,-4305441243766195)]⟩
def f9725 : AnnotatedLeaf := [⟨⟨32311843332545941,[4, 0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨10735924717417531,[4, 0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨29009825987964463,[2, 7, 1, 11, 4, 9, 6]⟩,(.rotate 6 .terminal)⟩]
def t9725 : CornerProof.Search := .done
def c9744 : Cut := ⟨9744,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16543094849074194),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9621566624964007),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9744 : AnnotatedLeaf := [⟨⟨20768220410295338,[6, 2, 1, 11, 5, 4, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨31409795641532255,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨19879577986100342,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩]
def t9744 : CornerProof.Search := .done
def c9746 : Cut := ⟨9746,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f9746 : AnnotatedLeaf := [⟨⟨33820648110479827,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨17541441501427422,[0, 9, 6, 2, 1, 11, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨20695504426020685,[0, 9, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t9746 : CornerProof.Search := .done
def c9749 : Cut := ⟨9749,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9749 : AnnotatedLeaf := [⟨⟨12164191464647085,[4, 6, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24162296083759457,[2, 7, 10, 1, 4, 0, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨35731106489521392,[0, 6, 2, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t9749 : CornerProof.Search := .done
def c9757 : Cut := ⟨9757,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9757 : AnnotatedLeaf := [⟨⟨5408153016847412,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨46348975925241336,[2, 7, 10, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨20300465095839186,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9757 : CornerProof.Search := .done
def c9758 : Cut := ⟨9758,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f9758 : AnnotatedLeaf := [⟨⟨18763805936978742,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨20843312730749486,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32450475370199706,[0, 9, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9758 : CornerProof.Search := .done
def cuts : List Cut := [c9662,c9663,c9665,c9680,c9683,c9688,c9696,c9701,c9709,c9715,c9719,c9724,c9725,c9744,c9746,c9749,c9757,c9758]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9662,t9662,c9662.box),(f9663,t9663,c9663.box),(f9665,t9665,c9665.box),(f9680,t9680,c9680.box),(f9683,t9683,c9683.box),(f9688,t9688,c9688.box),(f9696,t9696,c9696.box),(f9701,t9701,c9701.box),(f9709,t9709,c9709.box),(f9715,t9715,c9715.box),(f9719,t9719,c9719.box),(f9724,t9724,c9724.box),(f9725,t9725,c9725.box),(f9744,t9744,c9744.box),(f9746,t9746,c9746.box),(f9749,t9749,c9749.box),(f9757,t9757,c9757.box),(f9758,t9758,c9758.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9662 : FifthStrict.CornerKernel.rawCheck f9662 t9662 c9662.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9662 : StrictCut c9662 := physical c9662 f9662 t9662 check9662
theorem check9663 : FifthStrict.CornerKernel.rawCheck f9663 t9663 c9663.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9663 : StrictCut c9663 := physical c9663 f9663 t9663 check9663
theorem check9665 : FifthStrict.CornerKernel.rawCheck f9665 t9665 c9665.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9665 : StrictCut c9665 := physical c9665 f9665 t9665 check9665
theorem check9680 : FifthStrict.CornerKernel.rawCheck f9680 t9680 c9680.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9680 : StrictCut c9680 := physical c9680 f9680 t9680 check9680
theorem check9683 : FifthStrict.CornerKernel.rawCheck f9683 t9683 c9683.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9683 : StrictCut c9683 := physical c9683 f9683 t9683 check9683
theorem check9688 : FifthStrict.CornerKernel.rawCheck f9688 t9688 c9688.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9688 : StrictCut c9688 := physical c9688 f9688 t9688 check9688
theorem check9696 : FifthStrict.CornerKernel.rawCheck f9696 t9696 c9696.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9696 : StrictCut c9696 := physical c9696 f9696 t9696 check9696
theorem check9701 : FifthStrict.CornerKernel.rawCheck f9701 t9701 c9701.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9701 : StrictCut c9701 := physical c9701 f9701 t9701 check9701
theorem check9709 : FifthStrict.CornerKernel.rawCheck f9709 t9709 c9709.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9709 : StrictCut c9709 := physical c9709 f9709 t9709 check9709
theorem check9715 : FifthStrict.CornerKernel.rawCheck f9715 t9715 c9715.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9715 : StrictCut c9715 := physical c9715 f9715 t9715 check9715
theorem check9719 : FifthStrict.CornerKernel.rawCheck f9719 t9719 c9719.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9719 : StrictCut c9719 := physical c9719 f9719 t9719 check9719
theorem check9724 : FifthStrict.CornerKernel.rawCheck f9724 t9724 c9724.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9724 : StrictCut c9724 := physical c9724 f9724 t9724 check9724
theorem check9725 : FifthStrict.CornerKernel.rawCheck f9725 t9725 c9725.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9725 : StrictCut c9725 := physical c9725 f9725 t9725 check9725
theorem check9744 : FifthStrict.CornerKernel.rawCheck f9744 t9744 c9744.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9744 : StrictCut c9744 := physical c9744 f9744 t9744 check9744
theorem check9746 : FifthStrict.CornerKernel.rawCheck f9746 t9746 c9746.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9746 : StrictCut c9746 := physical c9746 f9746 t9746 check9746
theorem check9749 : FifthStrict.CornerKernel.rawCheck f9749 t9749 c9749.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9749 : StrictCut c9749 := physical c9749 f9749 t9749 check9749
theorem check9757 : FifthStrict.CornerKernel.rawCheck f9757 t9757 c9757.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9757 : StrictCut c9757 := physical c9757 f9757 t9757 check9757
theorem check9758 : FifthStrict.CornerKernel.rawCheck f9758 t9758 c9758.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9758 : StrictCut c9758 := physical c9758 f9758 t9758 check9758
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9662
  · exact area9663
  · exact area9665
  · exact area9680
  · exact area9683
  · exact area9688
  · exact area9696
  · exact area9701
  · exact area9709
  · exact area9715
  · exact area9719
  · exact area9724
  · exact area9725
  · exact area9744
  · exact area9746
  · exact area9749
  · exact area9757
  · exact area9758
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0250
