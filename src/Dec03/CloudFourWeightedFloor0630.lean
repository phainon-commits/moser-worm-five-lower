import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0630
def c11445 : Cut := ⟨11445,[(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(7074237752028440,10611356628042660),(-16318180760227671,-10878787173485114),(-15069044353181680,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11445 : AnnotatedLeaf := [⟨⟨1594480930863337,[2, 7, 10, 1, 0, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨18351482943936577,[0, 6, 2, 1, 11, 8]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨23555167931219036,[2, 7, 10, 1, 0, 9, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4234361043168157,[0, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24322101188740827,[0, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11445 : CornerProof.Search := .done
theorem check11445 : FifthStrict.CornerKernel.rawCheck f11445 t11445 c11445.box = true := by decide +kernel
theorem area11445 : StrictCut c11445 := physical c11445 f11445 t11445 check11445
def c11472 : Cut := ⟨11472,[(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(3537118876014220,5305678314021330),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11472 : AnnotatedLeaf := [⟨⟨9299654727919117,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨21365390082779698,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11299867037288009,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1693128496082720,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28399553693858391,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11472 : CornerProof.Search := .done
theorem check11472 : FifthStrict.CornerKernel.rawCheck f11472 t11472 c11472.box = true := by decide +kernel
theorem area11472 : StrictCut c11472 := physical c11472 f11472 t11472 check11472
def c11473 : Cut := ⟨11473,[(73100456770960552,73689976583629588),(346195509989891795,346637649849393573),(5305678314021330,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11473 : AnnotatedLeaf := [⟨⟨9299654727919117,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨21365390082779698,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨11299867037288009,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨1693128496082720,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨28399553693858391,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.rotate 10 .terminal)⟩]
def t11473 : CornerProof.Search := .done
theorem check11473 : FifthStrict.CornerKernel.rawCheck f11473 t11473 c11473.box = true := by decide +kernel
theorem area11473 : StrictCut c11473 := physical c11473 f11473 t11473 check11473
def c11481 : Cut := ⟨11481,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9687242798473938),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f11481 : AnnotatedLeaf := [⟨⟨9299654727919117,[2, 7, 10, 1, 11, 12, 0, 6]⟩,(.rotate 7 .terminal)⟩,⟨⟨21365390082779698,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11299867037288009,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1693128496082720,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨28399553693858391,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t11481 : CornerProof.Search := .done
theorem check11481 : FifthStrict.CornerKernel.rawCheck f11481 t11481 c11481.box = true := by decide +kernel
theorem area11481 : StrictCut c11481 := physical c11481 f11481 t11481 check11481
def c11484 : Cut := ⟨11484,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11484 : AnnotatedLeaf := [⟨⟨3698193884410065,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2684875753685984,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11072562942162434,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨2217932168026669,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨52384029289642782,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11484 : CornerProof.Search := .done
theorem check11484 : FifthStrict.CornerKernel.rawCheck f11484 t11484 c11484.box = true := by decide +kernel
theorem area11484 : StrictCut c11484 := physical c11484 f11484 t11484 check11484
def c11546 : Cut := ⟨11546,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11546 : AnnotatedLeaf := [⟨⟨11882101692544097,[6, 2, 10, 1, 11, 3, 5, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨2593921199726797,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9555010484115687,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2577492212401338,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨45449068449140014,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11546 : CornerProof.Search := .done
theorem check11546 : FifthStrict.CornerKernel.rawCheck f11546 t11546 c11546.box = true := by decide +kernel
theorem area11546 : StrictCut c11546 := physical c11546 f11546 t11546 check11546
def c11548 : Cut := ⟨11548,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f11548 : AnnotatedLeaf := [⟨⟨11882101692544097,[6, 2, 10, 1, 11, 3, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2593921199726797,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨9555010484115687,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2577492212401338,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨45449068449140014,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11548 : CornerProof.Search := .done
theorem check11548 : FifthStrict.CornerKernel.rawCheck f11548 t11548 c11548.box = true := by decide +kernel
theorem area11548 : StrictCut c11548 := physical c11548 f11548 t11548 check11548
def c11549 : Cut := ⟨11549,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-10763603109415486,-9687242798473938),(-1359848396685640,0),(-4305441243766195,-2227306716895815)]⟩
def f11549 : AnnotatedLeaf := [⟨⟨11882101692544097,[6, 2, 10, 1, 11, 3, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2593921199726797,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨9555010484115687,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2577492212401338,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨45449068449140014,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11549 : CornerProof.Search := .done
theorem check11549 : FifthStrict.CornerKernel.rawCheck f11549 t11549 c11549.box = true := by decide +kernel
theorem area11549 : StrictCut c11549 := physical c11549 f11549 t11549 check11549
def c11550 : Cut := ⟨11550,[(70742377520284405,75458536021636699),(343100530973379353,343984810692382908),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-8072702332061615,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-1359848396685640,0),(-4305441243766195,-2230575969937316)]⟩
def f11550 : AnnotatedLeaf := [⟨⟨11882101692544097,[6, 2, 10, 1, 11, 3, 5, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨2593921199726797,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 3 .terminal)⟩,⟨⟨9555010484115687,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨2577492212401338,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨45449068449140014,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11550 : CornerProof.Search := .done
theorem check11550 : FifthStrict.CornerKernel.rawCheck f11550 t11550 c11550.box = true := by decide +kernel
theorem area11550 : StrictCut c11550 := physical c11550 f11550 t11550 check11550
def c11551 : Cut := ⟨11551,[(70742377520284405,75458536021636699),(343542670832881130,343984810692382908),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-7669067215458535,-7534522176590841),(-12238635570170754,-10878787173485114),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f11551 : AnnotatedLeaf := [⟨⟨11882101692544097,[6, 2, 10, 1, 11, 3, 5, 0, 9]⟩,.terminal⟩,⟨⟨2593921199726797,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.rotate 2 .terminal)⟩,⟨⟨9555010484115687,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨2577492212401338,[0, 9, 6, 2, 7, 10, 1, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨45449068449140014,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 2 .terminal)⟩]
def t11551 : CornerProof.Search := .done
theorem check11551 : FifthStrict.CornerKernel.rawCheck f11551 t11551 c11551.box = true := by decide +kernel
theorem area11551 : StrictCut c11551 := physical c11551 f11551 t11551 check11551
def c11626 : Cut := ⟨11626,[(69563337894946331,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8442999822639063,-6458161865649292),(-11898673470999344,-11558711371827934),(-8610882487532389,-8072702332061615),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f11626 : AnnotatedLeaf := [⟨⟨10421998963205939,[0, 6, 2, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨14195995278590080,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨1671604822357601,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15063720392909907,[6, 2, 7, 1, 11, 5, 12, 0]⟩,.terminal⟩,⟨⟨30704274580864407,[0, 6, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩]
def t11626 : CornerProof.Search := .done
theorem check11626 : FifthStrict.CornerKernel.rawCheck f11626 t11626 c11626.box = true := by decide +kernel
theorem area11626 : StrictCut c11626 := physical c11626 f11626 t11626 check11626
def c11644 : Cut := ⟨11644,[(69563337894946331,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11644 : AnnotatedLeaf := [⟨⟨22309504266614446,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨16744116241748927,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11303340152566383,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12689706501849083,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9010926875149094,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t11644 : CornerProof.Search := .done
theorem check11644 : FifthStrict.CornerKernel.rawCheck f11644 t11644 c11644.box = true := by decide +kernel
theorem area11644 : StrictCut c11644 := physical c11644 f11644 t11644 check11644
def c11685 : Cut := ⟨11685,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(10878787173485113,12238635570170752),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11685 : AnnotatedLeaf := [⟨⟨12553997107658421,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.rotate 7 .terminal)⟩,⟨⟨10867607221597346,[0, 6, 2, 7, 10, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨10863762012206700,[0, 9, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15304274927766614,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22467952768698852,[0, 9, 6, 2, 7, 10, 11, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t11685 : CornerProof.Search := .done
theorem check11685 : FifthStrict.CornerKernel.rawCheck f11685 t11685 c11685.box = true := by decide +kernel
theorem area11685 : StrictCut c11685 := physical c11685 f11685 t11685 check11685
def c11689 : Cut := ⟨11689,[(68384298269608258,69563337894946331),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-8072702332061615),(12238635570170752,13598483966856391),(-10225422953944712,-9687242798473938),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11689 : AnnotatedLeaf := [⟨⟨7917730586580033,[0, 9, 2, 7, 10, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21125335684619487,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨17669296028717491,[0, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨8959989064682380,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16385242673328542,[0, 9, 6, 2, 7, 10, 11, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t11689 : CornerProof.Search := .done
theorem check11689 : FifthStrict.CornerKernel.rawCheck f11689 t11689 c11689.box = true := by decide +kernel
theorem area11689 : StrictCut c11689 := physical c11689 f11689 t11689 check11689
def c11704 : Cut := ⟨11704,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-1359848396685640,-679924198342820),(-9687242798473938,-9149062643003164),(-1359848396685640,0),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f11704 : AnnotatedLeaf := [⟨⟨6358139584056371,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26527531267822221,[0, 9, 6, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7608537647516372,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨15495390474187243,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16067995064345727,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11704 : CornerProof.Search := .done
theorem check11704 : FifthStrict.CornerKernel.rawCheck f11704 t11704 c11704.box = true := by decide +kernel
theorem area11704 : StrictCut c11704 := physical c11704 f11704 t11704 check11704
def c11716 : Cut := ⟨11716,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(13598483966856391,16318180760227669),(-8610882487532389,-7534522176590841),(8159090380113834,9518938776799473),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11716 : AnnotatedLeaf := [⟨⟨6057335956435912,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨11007681142576860,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨14115373351189746,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 11 true) .terminal .terminal))⟩,⟨⟨27058305875239241,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨13818897712486175,[0, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t11716 : CornerProof.Search := .done
theorem check11716 : FifthStrict.CornerKernel.rawCheck f11716 t11716 c11716.box = true := by decide +kernel
theorem area11716 : StrictCut c11716 := physical c11716 f11716 t11716 check11716
def c11729 : Cut := ⟨11729,[(73100456770960552,75458536021636699),(346637649849393573,347521929568397128),(7074237752028440,10611356628042660),(12238635570170752,13598483966856391),(-8610882487532389,-7534522176590841),(5439393586742556,6799241983428195),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f11729 : AnnotatedLeaf := [⟨⟨2792494130669599,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17625878013660313,[0, 9, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨16944772629221626,[0, 6, 2, 7, 10, 11, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4632308181265102,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 6 true (.side 4 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal))⟩,⟨⟨30062141083111293,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11729 : CornerProof.Search := .done
theorem check11729 : FifthStrict.CornerKernel.rawCheck f11729 t11729 c11729.box = true := by decide +kernel
theorem area11729 : StrictCut c11729 := physical c11729 f11729 t11729 check11729
def c11741 : Cut := ⟨11741,[(56593902016227524,61310060517579817),(85775132743344838,86659412462348393),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-7534522176590841,-6996342021120067),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f11741 : AnnotatedLeaf := [⟨⟨13099052769480460,[2, 5, 10, 11, 7, 12, 0]⟩,(.cut 2 5 true (.side 11 true) .terminal .terminal)⟩,⟨⟨11996890364598349,[0, 2, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9378613700705008,[0, 9, 2, 10, 1, 3, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17277947975627824,[2, 10, 11, 4, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨20305089227516293,[0, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩]
def t11741 : CornerProof.Search := .done
theorem check11741 : FifthStrict.CornerKernel.rawCheck f11741 t11741 c11741.box = true := by decide +kernel
theorem area11741 : StrictCut c11741 := physical c11741 f11741 t11741 check11741
def cuts : List Cut := [c11445,c11472,c11473,c11481,c11484,c11546,c11548,c11549,c11550,c11551,c11626,c11644,c11685,c11689,c11704,c11716,c11729,c11741]
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area11445
  · exact area11472
  · exact area11473
  · exact area11481
  · exact area11484
  · exact area11546
  · exact area11548
  · exact area11549
  · exact area11550
  · exact area11551
  · exact area11626
  · exact area11644
  · exact area11685
  · exact area11689
  · exact area11704
  · exact area11716
  · exact area11729
  · exact area11741
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0630
