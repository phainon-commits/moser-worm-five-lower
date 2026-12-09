import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0268
def c12013 : Cut := ⟨12013,[(61310060517579817,62489100142917890),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f12013 : AnnotatedLeaf := [⟨⟨14954772898540542,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨21480196420941378,[0, 9, 2, 7, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨35622624718446014,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t12013 : CornerProof.Search := .done
def c12016 : Cut := ⟨12016,[(61310060517579817,62489100142917890),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(679924198342819,1019886297514229),(-3229080932824647,-2959990855089260),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f12016 : AnnotatedLeaf := [⟨⟨8135166754490084,[0, 9, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨39542998898642400,[0, 6, 2, 7, 1, 11, 3, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩,⟨⟨24379428384795450,[0, 6, 2, 7, 10, 1, 11, 8, 4, 5]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩]
def t12016 : CornerProof.Search := .done
def c12022 : Cut := ⟨12022,[(61310060517579817,63668139768255964),(313035020527258482,314803579965265592),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12022 : AnnotatedLeaf := [⟨⟨19095665942577515,[0, 9, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨1766595032256871,[0, 9, 7, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨51195333063093548,[0, 9, 6, 7, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩]
def t12022 : CornerProof.Search := .done
def c12027 : Cut := ⟨12027,[(61310060517579817,63668139768255964),(314803579965265592,316572139403272702),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12027 : AnnotatedLeaf := [⟨⟨5096081953362688,[2, 1, 11, 5, 12, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13942736095953642,[0, 9, 6, 2, 10, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨53018775988611604,[2, 7, 3, 5, 12, 0, 9, 6]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩]
def t12027 : CornerProof.Search := .done
def c12032 : Cut := ⟨12032,[(61310060517579817,63668139768255964),(316572139403272702,318340698841279812),(5305678314021330,7074237752028440),(16318180760227669,16998104958570488),(-7534522176590841,-6458161865649292),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(1359848396685639,2039772595028458),(-2152720621883098,-1076360310941549)]⟩
def f12032 : AnnotatedLeaf := [⟨⟨6448699328009125,[0, 9, 6, 2, 7, 3, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨32556793258776451,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨33052101451142359,[2, 1, 5, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩]
def t12032 : CornerProof.Search := .done
def c12035 : Cut := ⟨12035,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(12918559768513571,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12035 : AnnotatedLeaf := [⟨⟨18399007647041681,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45756360292700173,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7902226098186080,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12035 : CornerProof.Search := .done
def c12037 : Cut := ⟨12037,[(63668139768255964,66026219018932111),(312150740808254927,313035020527258482),(4421398595017775,5305678314021330),(14278408165199210,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f12037 : AnnotatedLeaf := [⟨⟨18399007647041681,[0, 2, 10, 1, 11, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨45756360292700173,[0, 9, 6, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨7902226098186080,[0, 9, 2, 10, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t12037 : CornerProof.Search := .done
def c12042 : Cut := ⟨12042,[(56593902016227524,58951981266903670),(331604894626333137,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-2152720621883098,-128599746927609),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f12042 : AnnotatedLeaf := [⟨⟨9126450600579640,[2, 12, 1, 5, 10, 0, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨27555143291805275,[0, 6, 2, 7, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35376000145543020,[2, 1, 8, 4, 10, 0, 6]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩]
def t12042 : CornerProof.Search := .done
def c12060 : Cut := ⟨12060,[(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,0)]⟩
def f12060 : AnnotatedLeaf := [⟨⟨23432102904534312,[0, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨1450723435089804,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨47174767698303818,[0, 6, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t12060 : CornerProof.Search := .done
def c12062 : Cut := ⟨12062,[(61310060517579817,66026219018932111),(314803579965265592,318340698841279812),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]⟩
def f12062 : AnnotatedLeaf := [⟨⟨23432102904534312,[0, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨1450723435089804,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨47174767698303818,[0, 6, 7, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩]
def t12062 : CornerProof.Search := .done
def c12064 : Cut := ⟨12064,[(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(0,2719696793371278),(-1076360310941549,0)]⟩
def f12064 : AnnotatedLeaf := [⟨⟨23432102904534312,[0, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨1450723435089804,[0, 9, 2, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨47174767698303818,[0, 6, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t12064 : CornerProof.Search := .done
def c12066 : Cut := ⟨12066,[(61310060517579817,66026219018932111),(318340698841279812,321877817717294032),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-1076360310941549,0)]⟩
def f12066 : AnnotatedLeaf := [⟨⟨23432102904534312,[0, 2, 1, 11, 5, 12]⟩,.terminal⟩,⟨⟨1450723435089804,[0, 9, 2, 1, 11, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨47174767698303818,[0, 6, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t12066 : CornerProof.Search := .done
def c12075 : Cut := ⟨12075,[(61310060517579817,66026219018932111),(325414936593308252,332489174345336692),(222838489188895868,226375608064910089),(-8839014578456656,-8159090380113836),(-2152720621883098,0),(-11558711371827934,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,2152720621883097)]⟩
def f12075 : AnnotatedLeaf := [⟨⟨42575063878441151,[0, 6, 2, 7, 12, 1, 5, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨19489506142847123,[0, 6, 2, 12, 1, 3, 5, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨9993024016639660,[0, 6, 2, 1, 9, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩]
def t12075 : CornerProof.Search := .done
def c12079 : Cut := ⟨12079,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(10878787173485113,12238635570170752),(-8094279258020332,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12079 : AnnotatedLeaf := [⟨⟨19275274251518257,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨9795076987951,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨52772524709421726,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12079 : CornerProof.Search := .done
def c12080 : Cut := ⟨12080,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f12080 : AnnotatedLeaf := [⟨⟨4337469403164172,[0, 9, 6, 2, 10, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨7697964292251578,[0, 9, 6, 2, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨60022160342512185,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t12080 : CornerProof.Search := .done
def c12082 : Cut := ⟨12082,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(0,3537118876014220),(12238635570170752,13598483966856391),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f12082 : AnnotatedLeaf := [⟨⟨32300185822670641,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨33931649087100365,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨5825759128156928,[0, 6, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t12082 : CornerProof.Search := .done
def c12084 : Cut := ⟨12084,[(61310060517579817,66026219018932111),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(10878787173485113,12238635570170752),(-8507763747008472,-6458161865649292),(4079545190056917,5439393586742556),(-8610882487532389,-6458161865649292),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f12084 : AnnotatedLeaf := [⟨⟨19275274251518257,[0, 6, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨9795076987951,[0, 6, 2, 7, 10, 11, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨52772524709421726,[0, 6, 2, 10, 11, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t12084 : CornerProof.Search := .done
def c12095 : Cut := ⟨12095,[(66026219018932111,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,4079545190056917),(-1076360310941549,0)]⟩
def f12095 : AnnotatedLeaf := [⟨⟨14186437026531299,[0, 2, 10, 1, 3, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14006093946484495,[0, 9, 6, 7, 1, 3, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨43865063064912141,[7, 1, 11, 5, 12, 0, 9, 6]⟩,(.rotate 1 .terminal)⟩]
def t12095 : CornerProof.Search := .done
def cuts : List Cut := [c12013,c12016,c12022,c12027,c12032,c12035,c12037,c12042,c12060,c12062,c12064,c12066,c12075,c12079,c12080,c12082,c12084,c12095]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f12013,t12013,c12013.box),(f12016,t12016,c12016.box),(f12022,t12022,c12022.box),(f12027,t12027,c12027.box),(f12032,t12032,c12032.box),(f12035,t12035,c12035.box),(f12037,t12037,c12037.box),(f12042,t12042,c12042.box),(f12060,t12060,c12060.box),(f12062,t12062,c12062.box),(f12064,t12064,c12064.box),(f12066,t12066,c12066.box),(f12075,t12075,c12075.box),(f12079,t12079,c12079.box),(f12080,t12080,c12080.box),(f12082,t12082,c12082.box),(f12084,t12084,c12084.box),(f12095,t12095,c12095.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check12013 : FifthStrict.CornerKernel.rawCheck f12013 t12013 c12013.box = true := check_of_batch batchCheckOK 0 rfl
theorem area12013 : StrictCut c12013 := physical c12013 f12013 t12013 check12013
theorem check12016 : FifthStrict.CornerKernel.rawCheck f12016 t12016 c12016.box = true := check_of_batch batchCheckOK 1 rfl
theorem area12016 : StrictCut c12016 := physical c12016 f12016 t12016 check12016
theorem check12022 : FifthStrict.CornerKernel.rawCheck f12022 t12022 c12022.box = true := check_of_batch batchCheckOK 2 rfl
theorem area12022 : StrictCut c12022 := physical c12022 f12022 t12022 check12022
theorem check12027 : FifthStrict.CornerKernel.rawCheck f12027 t12027 c12027.box = true := check_of_batch batchCheckOK 3 rfl
theorem area12027 : StrictCut c12027 := physical c12027 f12027 t12027 check12027
theorem check12032 : FifthStrict.CornerKernel.rawCheck f12032 t12032 c12032.box = true := check_of_batch batchCheckOK 4 rfl
theorem area12032 : StrictCut c12032 := physical c12032 f12032 t12032 check12032
theorem check12035 : FifthStrict.CornerKernel.rawCheck f12035 t12035 c12035.box = true := check_of_batch batchCheckOK 5 rfl
theorem area12035 : StrictCut c12035 := physical c12035 f12035 t12035 check12035
theorem check12037 : FifthStrict.CornerKernel.rawCheck f12037 t12037 c12037.box = true := check_of_batch batchCheckOK 6 rfl
theorem area12037 : StrictCut c12037 := physical c12037 f12037 t12037 check12037
theorem check12042 : FifthStrict.CornerKernel.rawCheck f12042 t12042 c12042.box = true := check_of_batch batchCheckOK 7 rfl
theorem area12042 : StrictCut c12042 := physical c12042 f12042 t12042 check12042
theorem check12060 : FifthStrict.CornerKernel.rawCheck f12060 t12060 c12060.box = true := check_of_batch batchCheckOK 8 rfl
theorem area12060 : StrictCut c12060 := physical c12060 f12060 t12060 check12060
theorem check12062 : FifthStrict.CornerKernel.rawCheck f12062 t12062 c12062.box = true := check_of_batch batchCheckOK 9 rfl
theorem area12062 : StrictCut c12062 := physical c12062 f12062 t12062 check12062
theorem check12064 : FifthStrict.CornerKernel.rawCheck f12064 t12064 c12064.box = true := check_of_batch batchCheckOK 10 rfl
theorem area12064 : StrictCut c12064 := physical c12064 f12064 t12064 check12064
theorem check12066 : FifthStrict.CornerKernel.rawCheck f12066 t12066 c12066.box = true := check_of_batch batchCheckOK 11 rfl
theorem area12066 : StrictCut c12066 := physical c12066 f12066 t12066 check12066
theorem check12075 : FifthStrict.CornerKernel.rawCheck f12075 t12075 c12075.box = true := check_of_batch batchCheckOK 12 rfl
theorem area12075 : StrictCut c12075 := physical c12075 f12075 t12075 check12075
theorem check12079 : FifthStrict.CornerKernel.rawCheck f12079 t12079 c12079.box = true := check_of_batch batchCheckOK 13 rfl
theorem area12079 : StrictCut c12079 := physical c12079 f12079 t12079 check12079
theorem check12080 : FifthStrict.CornerKernel.rawCheck f12080 t12080 c12080.box = true := check_of_batch batchCheckOK 14 rfl
theorem area12080 : StrictCut c12080 := physical c12080 f12080 t12080 check12080
theorem check12082 : FifthStrict.CornerKernel.rawCheck f12082 t12082 c12082.box = true := check_of_batch batchCheckOK 15 rfl
theorem area12082 : StrictCut c12082 := physical c12082 f12082 t12082 check12082
theorem check12084 : FifthStrict.CornerKernel.rawCheck f12084 t12084 c12084.box = true := check_of_batch batchCheckOK 16 rfl
theorem area12084 : StrictCut c12084 := physical c12084 f12084 t12084 check12084
theorem check12095 : FifthStrict.CornerKernel.rawCheck f12095 t12095 c12095.box = true := check_of_batch batchCheckOK 17 rfl
theorem area12095 : StrictCut c12095 := physical c12095 f12095 t12095 check12095
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area12013
  · exact area12016
  · exact area12022
  · exact area12027
  · exact area12032
  · exact area12035
  · exact area12037
  · exact area12042
  · exact area12060
  · exact area12062
  · exact area12064
  · exact area12066
  · exact area12075
  · exact area12079
  · exact area12080
  · exact area12082
  · exact area12084
  · exact area12095
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0268
