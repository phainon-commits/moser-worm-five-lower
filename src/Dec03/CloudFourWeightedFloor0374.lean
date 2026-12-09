import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0374
def c32870 : Cut := ⟨32870,[(62489100142917890,63078619955586927),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-679924198342820,-339962099171410),(-3767261088295421,-3498171010560034),(-4759469388399738,-3399620991714099),(-4843621399236970,-4305441243766195),(-1699810495857050,-1359848396685640),(-1345450388676937,-1076360310941549)]⟩
def f32870 : AnnotatedLeaf := [⟨⟨15341668279443874,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨12366031342788378,[9, 6, 2, 10, 1, 3, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44349894415695682,[9, 6, 2, 7, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t32870 : CornerProof.Search := .done
def c32871 : Cut := ⟨32871,[(62489100142917890,63668139768255964),(334257733783343802,339563412097365133),(5305678314021330,7074237752028440),(-2039772595028460,-1359848396685640),(-3767261088295421,-3229080932824647),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-2719696793371279,-2039772595028460),(-1614540466412324,-1076360310941549)]⟩
def f32871 : AnnotatedLeaf := [⟨⟨29948670548627887,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17518452174567967,[0, 9, 6, 2, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨24590471314732080,[0, 9, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t32871 : CornerProof.Search := .done
def c32872 : Cut := ⟨32872,[(62489100142917890,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-339962099171410,0),(-3767261088295421,-3229080932824647),(-4079545190056918,-2719696793371279),(-5381801554707744,-4305441243766195),(-1699810495857050,-1359848396685640),(-1614540466412324,-1076360310941549)]⟩
def f32872 : AnnotatedLeaf := [⟨⟨15341668279443874,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨12366031342788378,[9, 6, 2, 10, 1, 3, 5, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44349894415695682,[9, 6, 2, 7, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t32872 : CornerProof.Search := .done
def c32876 : Cut := ⟨32876,[(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-4419507289228328,-4079545190056918),(-3767261088295421,-3229080932824647),(-7479166181771017,-6799241983428197),(-4843621399236970,-4305441243766195),(-2379734694199870,-2039772595028460),(-1614540466412324,-1076360310941549)]⟩
def f32876 : AnnotatedLeaf := [⟨⟨30168940381423480,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩,⟨⟨6464868121811213,[4, 0, 9, 6, 2, 1, 11, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨35423785534693242,[2, 7, 10, 1, 5, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩]
def t32876 : CornerProof.Search := .done
def c32877 : Cut := ⟨32877,[(63078619955586927,63668139768255964),(336026293221350912,337794852659358022),(5305678314021330,6189958033024885),(-679924198342820,-339962099171410),(-3767261088295421,-3498171010560034),(-4759469388399738,-3399620991714099),(-4843621399236970,-4305441243766195),(-1699810495857050,-1359848396685640),(-1345450388676937,-1076360310941549)]⟩
def f32877 : AnnotatedLeaf := [⟨⟨15341668279443874,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨12366031342788378,[9, 6, 2, 10, 1, 3, 5, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨44349894415695682,[9, 6, 2, 7, 1, 11, 3, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 3 true) .terminal .terminal))⟩]
def t32877 : CornerProof.Search := .done
def c32884 : Cut := ⟨32884,[(0,2358079250676146),(313035020527258482,313477160386760259),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-16318180760227671,-14958332363542032),(16145404664123228,16414494741858615),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]⟩
def f32884 : AnnotatedLeaf := [⟨⟨9014498337743562,[5, 12, 0, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨20834203569990072,[5, 12, 0, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 6 true (.side 0 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨42208892130194301,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32884 : CornerProof.Search := .done
def c32886 : Cut := ⟨32886,[(0,2358079250676146),(313035020527258482,314803579965265592),(7074237752028440,10611356628042660),(-18357953355256130,-17678029156913310),(9687242798473936,10225422953944710),(-11558711371827934,-10878787173485114),(12378143575827807,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,3229080932824645)]⟩
def f32886 : AnnotatedLeaf := [⟨⟨38896391447637341,[4, 12, 9, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨26719143579296147,[5, 0, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6442059010994447,[5, 12, 9, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t32886 : CornerProof.Search := .done
def c32887 : Cut := ⟨32887,[(0,2358079250676146),(313035020527258482,314803579965265592),(0,7074237752028440),(-18357953355256130,-17678029156913310),(9687242798473936,10763603109415485),(-13598483966856393,-12238635570170754),(15069044353181679,16145404664123228),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f32887 : AnnotatedLeaf := [⟨⟨9014498337743562,[5, 12, 0, 7, 1, 11, 4]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20834203569990072,[5, 12, 0, 7, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 0 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨42208892130194301,[5, 0, 7, 10, 1, 11, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32887 : CornerProof.Search := .done
def c32888 : Cut := ⟨32888,[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12238635570170754,-11558711371827934),(11839963420357033,12378143575827807),(-5439393586742557,-4079545190056918),(0,4225922085865639)]⟩
def f32888 : AnnotatedLeaf := [⟨⟨14789355900400005,[9, 7, 10, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨19884272178063942,[2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨37383965959463987,[9, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32888 : CornerProof.Search := .done
def c32889 : Cut := ⟨32889,[(0,4716158501352293),(311266461089251372,312150740808254927),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(8610882487532388,10763603109415485),(-12918559768513574,-12578597669342164),(12647233653563194,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3732421241578082)]⟩
def f32889 : AnnotatedLeaf := [⟨⟨4096751638696497,[4, 12, 9, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨55114755379415532,[5, 12, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨12846087019815906,[4, 12, 9, 7, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t32889 : CornerProof.Search := .done
def c32895 : Cut := ⟨32895,[(3537118876014219,4716158501352293),(313919300246262037,314803579965265592),(7074237752028440,8842797190035550),(-19887782801527474,-19717801751941769),(8610882487532388,9687242798473936),(-14278408165199213,-13598483966856393),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,3229080932824645)]⟩
def f32895 : AnnotatedLeaf := [⟨⟨20015339609356975,[4, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨472175543447220,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨51570078885123740,[2, 7, 10, 1, 11, 5, 0]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t32895 : CornerProof.Search := .done
def c32896 : Cut := ⟨32896,[(4716158501352293,7074237752028440),(313919300246262037,314803579965265592),(7074237752028440,10611356628042660),(-19717801751941769,-19037877553598949),(8610882487532388,9687242798473936),(-13598483966856393,-12238635570170754),(12378143575827807,12916323731298582),(-5439393586742557,-4079545190056918),(1076360310941548,4027004935796118)]⟩
def f32896 : AnnotatedLeaf := [⟨⟨16915536557477429,[4, 0, 2, 7, 1, 11]⟩,(.rotate 3 .terminal)⟩,⟨⟨30296047095002623,[5, 0, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨24846010385447882,[5, 12, 0, 2, 7, 10, 1, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩]
def t32896 : CornerProof.Search := .done
def c32906 : Cut := ⟨32906,[(16506554754733027,18864634005409174),(311266461089251372,318340698841279812),(0,14148475504056880),(-10878787173485114,-5439393586742557),(8610882487532388,10763603109415485),(-10878787173485114,-5439393586742557),(12916323731298582,16177890389243348),(-8159090380113836,-5439393586742557),(0,4305441243766194)]⟩
def f32906 : AnnotatedLeaf := [⟨⟨38321350984248648,[9, 2, 1, 11, 8, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2693398867330579,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨31042844186348708,[0, 2, 7, 10, 1, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩]
def t32906 : CornerProof.Search := .done
def c32914 : Cut := ⟨32914,[(58951981266903670,61310060517579817),(332489174345336692,334257733783343802),(3537118876014220,3979258735515997),(-10878787173485114,-9518938776799475),(-1076360310941549,0),(-11218749272656524,-10878787173485114),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f32914 : AnnotatedLeaf := [⟨⟨23057671902132472,[4, 0, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20531703247368856,[0, 9, 6, 2, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28468218888426607,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32914 : CornerProof.Search := .done
def c32917 : Cut := ⟨32917,[(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-2152720621883098,-1076360310941549),(-13598483966856393,-10878787173485114),(-4305441243766195,-800831526890902),(-6119317785085377,-5439393586742557),(0,1076360310941548)]⟩
def f32917 : AnnotatedLeaf := [⟨⟨30348793511719969,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3847339481335964,[9, 6, 2, 1, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨37861461044872002,[9, 6, 2, 7, 1, 4, 12]⟩,(.rotate 5 .terminal)⟩]
def t32917 : CornerProof.Search := .done
def c32919 : Cut := ⟨32919,[(58951981266903670,61310060517579817),(334257733783343802,336026293221350912),(1768559438007110,3537118876014220),(-9518938776799475,-8839014578456656),(-3229080932824647,-2152720621883098),(-11558711371827934,-10878787173485114),(-3229080932824647,-2152720621883098),(-4079545190056918,-2719696793371279),(0,1076360310941548)]⟩
def f32919 : AnnotatedLeaf := [⟨⟨19761464997005854,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29209089057533134,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨23087039983388946,[0, 9, 6, 2, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t32919 : CornerProof.Search := .done
def c32922 : Cut := ⟨32922,[(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,5305678314021330),(-16318180760227671,-13598483966856393),(-4305441243766195,-3229080932824647),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-5439393586742557,-4079545190056918),(0,1076360310941548)]⟩
def f32922 : AnnotatedLeaf := [⟨⟨9162489999191378,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12751044651393034,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨50144059387343522,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32922 : CornerProof.Search := .done
def c32923 : Cut := ⟨32923,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(3537118876014220,5305678314021330),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-13598483966856393,-10878787173485114),(-4305441243766195,-2152720621883098),(-2719696793371279,0),(0,1076360310941548)]⟩
def f32923 : AnnotatedLeaf := [⟨⟨30269622464135382,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26292554886136497,[4, 0, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15495416687656056,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 7 .terminal)⟩]
def t32923 : CornerProof.Search := .done
def cuts : List Cut := [c32870,c32871,c32872,c32876,c32877,c32884,c32886,c32887,c32888,c32889,c32895,c32896,c32906,c32914,c32917,c32919,c32922,c32923]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32870,t32870,c32870.box),(f32871,t32871,c32871.box),(f32872,t32872,c32872.box),(f32876,t32876,c32876.box),(f32877,t32877,c32877.box),(f32884,t32884,c32884.box),(f32886,t32886,c32886.box),(f32887,t32887,c32887.box),(f32888,t32888,c32888.box),(f32889,t32889,c32889.box),(f32895,t32895,c32895.box),(f32896,t32896,c32896.box),(f32906,t32906,c32906.box),(f32914,t32914,c32914.box),(f32917,t32917,c32917.box),(f32919,t32919,c32919.box),(f32922,t32922,c32922.box),(f32923,t32923,c32923.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32870 : FifthStrict.CornerKernel.rawCheck f32870 t32870 c32870.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32870 : StrictCut c32870 := physical c32870 f32870 t32870 check32870
theorem check32871 : FifthStrict.CornerKernel.rawCheck f32871 t32871 c32871.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32871 : StrictCut c32871 := physical c32871 f32871 t32871 check32871
theorem check32872 : FifthStrict.CornerKernel.rawCheck f32872 t32872 c32872.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32872 : StrictCut c32872 := physical c32872 f32872 t32872 check32872
theorem check32876 : FifthStrict.CornerKernel.rawCheck f32876 t32876 c32876.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32876 : StrictCut c32876 := physical c32876 f32876 t32876 check32876
theorem check32877 : FifthStrict.CornerKernel.rawCheck f32877 t32877 c32877.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32877 : StrictCut c32877 := physical c32877 f32877 t32877 check32877
theorem check32884 : FifthStrict.CornerKernel.rawCheck f32884 t32884 c32884.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32884 : StrictCut c32884 := physical c32884 f32884 t32884 check32884
theorem check32886 : FifthStrict.CornerKernel.rawCheck f32886 t32886 c32886.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32886 : StrictCut c32886 := physical c32886 f32886 t32886 check32886
theorem check32887 : FifthStrict.CornerKernel.rawCheck f32887 t32887 c32887.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32887 : StrictCut c32887 := physical c32887 f32887 t32887 check32887
theorem check32888 : FifthStrict.CornerKernel.rawCheck f32888 t32888 c32888.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32888 : StrictCut c32888 := physical c32888 f32888 t32888 check32888
theorem check32889 : FifthStrict.CornerKernel.rawCheck f32889 t32889 c32889.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32889 : StrictCut c32889 := physical c32889 f32889 t32889 check32889
theorem check32895 : FifthStrict.CornerKernel.rawCheck f32895 t32895 c32895.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32895 : StrictCut c32895 := physical c32895 f32895 t32895 check32895
theorem check32896 : FifthStrict.CornerKernel.rawCheck f32896 t32896 c32896.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32896 : StrictCut c32896 := physical c32896 f32896 t32896 check32896
theorem check32906 : FifthStrict.CornerKernel.rawCheck f32906 t32906 c32906.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32906 : StrictCut c32906 := physical c32906 f32906 t32906 check32906
theorem check32914 : FifthStrict.CornerKernel.rawCheck f32914 t32914 c32914.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32914 : StrictCut c32914 := physical c32914 f32914 t32914 check32914
theorem check32917 : FifthStrict.CornerKernel.rawCheck f32917 t32917 c32917.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32917 : StrictCut c32917 := physical c32917 f32917 t32917 check32917
theorem check32919 : FifthStrict.CornerKernel.rawCheck f32919 t32919 c32919.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32919 : StrictCut c32919 := physical c32919 f32919 t32919 check32919
theorem check32922 : FifthStrict.CornerKernel.rawCheck f32922 t32922 c32922.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32922 : StrictCut c32922 := physical c32922 f32922 t32922 check32922
theorem check32923 : FifthStrict.CornerKernel.rawCheck f32923 t32923 c32923.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32923 : StrictCut c32923 := physical c32923 f32923 t32923 check32923
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32870
  · exact area32871
  · exact area32872
  · exact area32876
  · exact area32877
  · exact area32884
  · exact area32886
  · exact area32887
  · exact area32888
  · exact area32889
  · exact area32895
  · exact area32896
  · exact area32906
  · exact area32914
  · exact area32917
  · exact area32919
  · exact area32922
  · exact area32923
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0374
