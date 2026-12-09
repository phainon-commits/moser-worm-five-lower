import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0258
def c10695 : Cut := ⟨10695,[(57772941641565597,58951981266903670),(141484755040568805,148558992792597245),(222838489188895868,226375608064910089),(-21757574346970227,-17151642848002707),(-6996342021120067,-6458161865649292),(-20895178252885200,-16318180760227671),(-12083761642873079,-8610882487532389),(-8159090380113836,-5439393586742557),(0,1874377988785270)]⟩
def f10695 : AnnotatedLeaf := [⟨⟨34424804559339699,[11, 8, 5, 1, 6, 10]⟩,.terminal⟩,⟨⟨20816896612104651,[4, 11, 2, 1, 6]⟩,.terminal⟩,⟨⟨16815892866483585,[8, 5, 12, 1, 6, 4, 11]⟩,(.rotate 6 .terminal)⟩]
def t10695 : CornerProof.Search := .done
def c10718 : Cut := ⟨10718,[(60131020892241743,60720540704910780),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10718 : AnnotatedLeaf := [⟨⟨35348338351431770,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11584627191768448,[2, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25124628494727717,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10718 : CornerProof.Search := .done
def c10725 : Cut := ⟨10725,[(60131020892241743,61310060517579817),(336026293221350912,337794852659358022),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10725 : AnnotatedLeaf := [⟨⟨33037717707560579,[0, 9, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18099822426925977,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨20920053903441378,[0, 9, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10725 : CornerProof.Search := .done
def c10728 : Cut := ⟨10728,[(60720540704910780,61310060517579817),(332489174345336692,333373454064340247),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10728 : AnnotatedLeaf := [⟨⟨35348338351431770,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11584627191768448,[2, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25124628494727717,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10728 : CornerProof.Search := .done
def c10731 : Cut := ⟨10731,[(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-2039772595028460,-1699810495857050),(-1076360310941549,-538180155470775)]⟩
def f10731 : AnnotatedLeaf := [⟨⟨35348338351431770,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11584627191768448,[2, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25124628494727717,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10731 : CornerProof.Search := .done
def c10732 : Cut := ⟨10732,[(60720540704910780,61310060517579817),(333373454064340247,334257733783343802),(3537118876014220,5305678314021330),(-679924198342820,0),(-3229080932824647,-2690900777353873),(-5439393586742557,-4759469388399738),(-4305441243766195,-3229080932824647),(-1699810495857050,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f10732 : AnnotatedLeaf := [⟨⟨35348338351431770,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11584627191768448,[2, 1, 11, 5, 0, 9]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25124628494727717,[0, 9, 6, 2, 1, 11, 3, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t10732 : CornerProof.Search := .done
def c10786 : Cut := ⟨10786,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(0,1359848396685639),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10786 : AnnotatedLeaf := [⟨⟨16805371521005325,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28691040208569488,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨26561182308353121,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩]
def t10786 : CornerProof.Search := .done
def c10787 : Cut := ⟨10787,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10787 : AnnotatedLeaf := [⟨⟨4738463928466472,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9800845765014338,[0, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨57518284344447125,[0, 6, 2, 7, 10, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 8 true) .terminal .terminal))⟩]
def t10787 : CornerProof.Search := .done
def c10789 : Cut := ⟨10789,[(60131020892241743,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(1359848396685639,2719696793371278),(-3767261088295421,-3229080932824647),(-1359848396685640,0),(-6458161865649292,-4305441243766195),(-679924198342820,0),(-1076360310941549,-538180155470775)]⟩
def f10789 : AnnotatedLeaf := [⟨⟨31964557578392407,[0, 9, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨33373623799202011,[0, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩,⟨⟨6719412660333516,[0, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10789 : CornerProof.Search := .done
def c10792 : Cut := ⟨10792,[(61310060517579817,63668139768255964),(332489174345336692,334257733783343802),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f10792 : AnnotatedLeaf := [⟨⟨22584133533409212,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨39423330618438198,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10050129886080524,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t10792 : CornerProof.Search := .done
def c10796 : Cut := ⟨10796,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f10796 : AnnotatedLeaf := [⟨⟨22584133533409212,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨39423330618438198,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10050129886080524,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t10796 : CornerProof.Search := .done
def c10800 : Cut := ⟨10800,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(0,3537118876014220),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f10800 : AnnotatedLeaf := [⟨⟨35233967673483642,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨7750134062392632,[0, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29073492302051660,[0, 2, 7, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t10800 : CornerProof.Search := .done
def c10802 : Cut := ⟨10802,[(61310060517579817,63668139768255964),(336026293221350912,337794852659358022),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f10802 : AnnotatedLeaf := [⟨⟨22584133533409212,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨39423330618438198,[0, 9, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10050129886080524,[0, 9, 2, 7, 1, 3, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t10802 : CornerProof.Search := .done
def c10807 : Cut := ⟨10807,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-3767261088295421,-3229080932824647),(-2719696793371279,-1359848396685640),(-5381801554707744,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f10807 : AnnotatedLeaf := [⟨⟨18514185802388597,[0, 9, 6, 2, 10, 1, 3, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4618283179391936,[0, 9, 6, 2, 1, 11, 3, 8, 4, 5]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨48925125056147401,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t10807 : CornerProof.Search := .done
def c10822 : Cut := ⟨10822,[(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9687242798473938),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10822 : AnnotatedLeaf := [⟨⟨35616861840305237,[0, 9, 2, 10, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨12890292853394787,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23550439344227911,[0, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t10822 : CornerProof.Search := .done
def c10823 : Cut := ⟨10823,[(58951981266903670,61310060517579817),(311266461089251372,312150740808254927),(3537118876014220,5305678314021330),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(6799241983428195,8159090380113834),(-10763603109415486,-9923543428330335),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10823 : AnnotatedLeaf := [⟨⟨16025344822953023,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38357409795548082,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17674839419426829,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10823 : CornerProof.Search := .done
def c10826 : Cut := ⟨10826,[(58951981266903670,61310060517579817),(311929670878504038,312150740808254927),(4421398595017775,5305678314021330),(12918559768513571,13598483966856391),(-7534522176590841,-6458161865649292),(5439393586742556,6799241983428195),(-10763603109415486,-9938608509515844),(2039772595028458,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f10826 : AnnotatedLeaf := [⟨⟨16025344822953023,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨38357409795548082,[0, 9, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17674839419426829,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t10826 : CornerProof.Search := .done
def c10849 : Cut := ⟨10849,[(66026219018932111,70742377520284405),(311266461089251372,314803579965265592),(205152894808824767,212227132560853208),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-15069044353181680,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]⟩
def f10849 : AnnotatedLeaf := [⟨⟨3730673128077394,[0, 6, 7, 8, 3, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨33664755862899168,[0, 6, 2, 3, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34662165046951372,[0, 7, 8, 3, 5, 10]⟩,.terminal⟩]
def t10849 : CornerProof.Search := .done
def cuts : List Cut := [c10695,c10718,c10725,c10728,c10731,c10732,c10786,c10787,c10789,c10792,c10796,c10800,c10802,c10807,c10822,c10823,c10826,c10849]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10695,t10695,c10695.box),(f10718,t10718,c10718.box),(f10725,t10725,c10725.box),(f10728,t10728,c10728.box),(f10731,t10731,c10731.box),(f10732,t10732,c10732.box),(f10786,t10786,c10786.box),(f10787,t10787,c10787.box),(f10789,t10789,c10789.box),(f10792,t10792,c10792.box),(f10796,t10796,c10796.box),(f10800,t10800,c10800.box),(f10802,t10802,c10802.box),(f10807,t10807,c10807.box),(f10822,t10822,c10822.box),(f10823,t10823,c10823.box),(f10826,t10826,c10826.box),(f10849,t10849,c10849.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10695 : FifthStrict.CornerKernel.rawCheck f10695 t10695 c10695.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10695 : StrictCut c10695 := physical c10695 f10695 t10695 check10695
theorem check10718 : FifthStrict.CornerKernel.rawCheck f10718 t10718 c10718.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10718 : StrictCut c10718 := physical c10718 f10718 t10718 check10718
theorem check10725 : FifthStrict.CornerKernel.rawCheck f10725 t10725 c10725.box = true := check_of_batch batchCheckOK 2 rfl
theorem area10725 : StrictCut c10725 := physical c10725 f10725 t10725 check10725
theorem check10728 : FifthStrict.CornerKernel.rawCheck f10728 t10728 c10728.box = true := check_of_batch batchCheckOK 3 rfl
theorem area10728 : StrictCut c10728 := physical c10728 f10728 t10728 check10728
theorem check10731 : FifthStrict.CornerKernel.rawCheck f10731 t10731 c10731.box = true := check_of_batch batchCheckOK 4 rfl
theorem area10731 : StrictCut c10731 := physical c10731 f10731 t10731 check10731
theorem check10732 : FifthStrict.CornerKernel.rawCheck f10732 t10732 c10732.box = true := check_of_batch batchCheckOK 5 rfl
theorem area10732 : StrictCut c10732 := physical c10732 f10732 t10732 check10732
theorem check10786 : FifthStrict.CornerKernel.rawCheck f10786 t10786 c10786.box = true := check_of_batch batchCheckOK 6 rfl
theorem area10786 : StrictCut c10786 := physical c10786 f10786 t10786 check10786
theorem check10787 : FifthStrict.CornerKernel.rawCheck f10787 t10787 c10787.box = true := check_of_batch batchCheckOK 7 rfl
theorem area10787 : StrictCut c10787 := physical c10787 f10787 t10787 check10787
theorem check10789 : FifthStrict.CornerKernel.rawCheck f10789 t10789 c10789.box = true := check_of_batch batchCheckOK 8 rfl
theorem area10789 : StrictCut c10789 := physical c10789 f10789 t10789 check10789
theorem check10792 : FifthStrict.CornerKernel.rawCheck f10792 t10792 c10792.box = true := check_of_batch batchCheckOK 9 rfl
theorem area10792 : StrictCut c10792 := physical c10792 f10792 t10792 check10792
theorem check10796 : FifthStrict.CornerKernel.rawCheck f10796 t10796 c10796.box = true := check_of_batch batchCheckOK 10 rfl
theorem area10796 : StrictCut c10796 := physical c10796 f10796 t10796 check10796
theorem check10800 : FifthStrict.CornerKernel.rawCheck f10800 t10800 c10800.box = true := check_of_batch batchCheckOK 11 rfl
theorem area10800 : StrictCut c10800 := physical c10800 f10800 t10800 check10800
theorem check10802 : FifthStrict.CornerKernel.rawCheck f10802 t10802 c10802.box = true := check_of_batch batchCheckOK 12 rfl
theorem area10802 : StrictCut c10802 := physical c10802 f10802 t10802 check10802
theorem check10807 : FifthStrict.CornerKernel.rawCheck f10807 t10807 c10807.box = true := check_of_batch batchCheckOK 13 rfl
theorem area10807 : StrictCut c10807 := physical c10807 f10807 t10807 check10807
theorem check10822 : FifthStrict.CornerKernel.rawCheck f10822 t10822 c10822.box = true := check_of_batch batchCheckOK 14 rfl
theorem area10822 : StrictCut c10822 := physical c10822 f10822 t10822 check10822
theorem check10823 : FifthStrict.CornerKernel.rawCheck f10823 t10823 c10823.box = true := check_of_batch batchCheckOK 15 rfl
theorem area10823 : StrictCut c10823 := physical c10823 f10823 t10823 check10823
theorem check10826 : FifthStrict.CornerKernel.rawCheck f10826 t10826 c10826.box = true := check_of_batch batchCheckOK 16 rfl
theorem area10826 : StrictCut c10826 := physical c10826 f10826 t10826 check10826
theorem check10849 : FifthStrict.CornerKernel.rawCheck f10849 t10849 c10849.box = true := check_of_batch batchCheckOK 17 rfl
theorem area10849 : StrictCut c10849 := physical c10849 f10849 t10849 check10849
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10695
  · exact area10718
  · exact area10725
  · exact area10728
  · exact area10731
  · exact area10732
  · exact area10786
  · exact area10787
  · exact area10789
  · exact area10792
  · exact area10796
  · exact area10800
  · exact area10802
  · exact area10807
  · exact area10822
  · exact area10823
  · exact area10826
  · exact area10849
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0258
