import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0372
def c32724 : Cut := ⟨32724,[(0,2358079250676146),(120262041784483484,127336279536511924),(212227132560853208,219301370312881648),(-24477271140341506,-21757574346970227),(8610882487532388,11368454553769853),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-6799241983428197,-5439393586742557),(8610882487532388,10763603109415485)]⟩
def f32724 : AnnotatedLeaf := [⟨⟨4371696900075679,[2, 8, 5, 12, 1, 4, 7, 11]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨40501728965867786,[2, 8, 5, 1, 9, 6, 4, 7, 11]⟩,(.cut 2 6 true (.side 1 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩,⟨⟨27184168171984469,[2, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩]
def t32724 : CornerProof.Search := .done
def c32725 : Cut := ⟨32725,[(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-4079545190056918,-2719696793371279),(6458161865649291,8610882487532388),(-5439393586742557,0),(5457825198721518,8610882487532388),(0,1359848396685639),(0,2152720621883097)]⟩
def f32725 : AnnotatedLeaf := [⟨⟨7207989442213079,[4, 10, 0, 8, 12, 1, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨6783747619126205,[0, 2, 12, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨58065856976588651,[0, 8, 12, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩]
def t32725 : CornerProof.Search := .done
def c32726 : Cut := ⟨32726,[(0,4716158501352293),(113187804032455044,120262041784483484),(219301370312881648,222838489188895868),(-21757574346970227,-16318180760227671),(4305441243766194,6458161865649291),(-19037877553598949,-13598483966856393),(8610882487532388,12916323731298582),(-4079545190056918,-2719696793371279),(4305441243766194,6458161865649291)]⟩
def f32726 : AnnotatedLeaf := [⟨⟨19039955766668596,[2, 3, 12, 1, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15106971435457978,[2, 12, 1, 9, 6, 4, 7, 11]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨37910666835801361,[2, 5, 12, 1, 9, 4, 7, 11]⟩,(.cut 3 7 true (.side 9 true) .terminal .terminal)⟩]
def t32726 : CornerProof.Search := .done
def c32730 : Cut := ⟨32730,[(0,4716158501352293),(120262041784483484,127336279536511924),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f32730 : AnnotatedLeaf := [⟨⟨37812598323813186,[2, 3, 12, 1, 9, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨5547506350878866,[2, 5, 1, 9, 4, 10, 11, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨28697489363235883,[2, 5, 12, 1, 4, 10, 11, 0]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩]
def t32730 : CornerProof.Search := .done
def c32740 : Cut := ⟨32740,[(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-8159090380113836),(-3912868589143802,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32740 : AnnotatedLeaf := [⟨⟨33318784223089419,[9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨16167616577768224,[4, 0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨22571193237070292,[4, 0, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩]
def t32740 : CornerProof.Search := .done
def c32742 : Cut := ⟨32742,[(56593902016227524,75458536021636699),(113187804032455044,127336279536511924),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]⟩
def f32742 : AnnotatedLeaf := [⟨⟨18840488942431264,[10, 0, 8, 2, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨22534265620575434,[2, 5, 1, 10, 11, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30682839474921236,[0, 2, 5, 12, 1, 9, 6, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩]
def t32742 : CornerProof.Search := .done
def c32757 : Cut := ⟨32757,[(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(5305678314021330,7074237752028440),(-16318180760227671,-14958332363542032),(-1076360310941549,0),(-16318180760227671,-13598483966856393),(-2152720621883098,-85677920462977),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f32757 : AnnotatedLeaf := [⟨⟨15380845416861543,[9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17219802054145589,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨39456946566920802,[4, 0, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t32757 : CornerProof.Search := .done
def c32768 : Cut := ⟨32768,[(60131020892241743,61310060517579817),(330720614907329582,336026293221350912),(1768559438007110,3537118876014220),(-2719696793371279,-2039772595028460),(-3229080932824647,-2690900777353873),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32768 : AnnotatedLeaf := [⟨⟨25108621188442567,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨22746036859149271,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24202935990336096,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t32768 : CornerProof.Search := .done
def c32773 : Cut := ⟨32773,[(61310060517579817,66026219018932111),(325414936593308252,339563412097365133),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-1076360310941549,0),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f32773 : AnnotatedLeaf := [⟨⟨23021398109293779,[2, 10, 1, 3, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9708721221701604,[5, 0, 9, 6, 2, 1, 3]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨39327474706932552,[0, 9, 6, 2, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t32773 : CornerProof.Search := .done
def c32774 : Cut := ⟨32774,[(61310060517579817,62489100142917890),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324),(-9518938776799475,-8159090380113836),(-3229080932824647,-2152720621883098),(-3739583090885509,-3399620991714099),(-1076360310941549,0)]⟩
def f32774 : AnnotatedLeaf := [⟨⟨27917813657724140,[5, 12, 0, 9, 6, 2, 1, 11, 8]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩,⟨⟨13913955212030983,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨30225825168172811,[2, 7, 1, 3, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t32774 : CornerProof.Search := .done
def c32776 : Cut := ⟨32776,[(61310060517579817,63668139768255964),(332489174345336692,336026293221350912),(1768559438007110,3537118876014220),(-6799241983428197,-6119317785085377),(-1614540466412324,-1076360310941549),(-9518938776799475,-8159090380113836),(-3229080932824647,-1076360310941549),(-3399620991714099,-2719696793371279),(-1076360310941549,0)]⟩
def f32776 : AnnotatedLeaf := [⟨⟨6052711792343668,[2, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨13994771464687044,[0, 9, 6, 2, 7, 10, 1, 3, 4, 12]⟩,(.rotate 7 .terminal)⟩,⟨⟨52010110780897223,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t32776 : CornerProof.Search := .done
def c32784 : Cut := ⟨32784,[(61310060517579817,63668139768255964),(337794852659358022,339563412097365133),(3537118876014220,7074237752028440),(-14958332363542032,-13598483966856393),(-4305441243766195,-3229080932824647),(-13598483966856393,-10878787173485114),(-6458161865649292,-4305441243766195),(-5779355685913967,-5439393586742557),(-1076360310941549,0)]⟩
def f32784 : AnnotatedLeaf := [⟨⟨409940551988226,[4, 0, 9, 2, 7, 1, 11, 5]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33327624542367553,[4, 12, 0, 9, 6, 2, 7, 1]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨38320028943572156,[4, 12, 0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 4 true (.side 12 true) .terminal (.cut 0 3 true (.side 2 true) .terminal .terminal))⟩]
def t32784 : CornerProof.Search := .done
def c32792 : Cut := ⟨32792,[(62489100142917890,63668139768255964),(334257733783343802,337794852659358022),(5305678314021330,6189958033024885),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873),(-8159090380113836,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1614540466412324,-1076360310941549)]⟩
def f32792 : AnnotatedLeaf := [⟨⟨32684629443936833,[0, 9, 2, 1, 8, 5, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨33220001442910356,[0, 9, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6152963151080746,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32792 : CornerProof.Search := .done
def c32794 : Cut := ⟨32794,[(62489100142917890,63668139768255964),(336026293221350912,339563412097365133),(5305678314021330,7074237752028440),(-6799241983428197,-6119317785085377),(-3229080932824647,-2690900777353873),(-9518938776799475,-6799241983428197),(-4305441243766195,-3229080932824647),(-3399620991714099,-2719696793371279),(-1076360310941549,-538180155470775)]⟩
def f32794 : AnnotatedLeaf := [⟨⟨4660310987287339,[0, 9, 6, 2, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨32770831151050872,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨34626451899589723,[2, 7, 1, 11, 8, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t32794 : CornerProof.Search := .done
def c32795 : Cut := ⟨32795,[(63668139768255964,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-1359848396685640,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f32795 : AnnotatedLeaf := [⟨⟨29432482298799895,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨34327988120105527,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8297123619022513,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t32795 : CornerProof.Search := .done
def c32801 : Cut := ⟨32801,[(58951981266903670,60131020892241743),(327183496031315362,332489174345336692),(3537118876014220,5305678314021330),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098),(-5439393586742557,-4079545190056918),(-5381801554707744,-4305441243766195),(-1359848396685640,-679924198342820),(-1076360310941549,0)]⟩
def f32801 : AnnotatedLeaf := [⟨⟨24128724282453274,[2, 7, 10, 1, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨29820161924736574,[2, 7, 10, 1, 11, 4, 12, 0, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨18108707830738086,[0, 9, 2, 7, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t32801 : CornerProof.Search := .done
def c32809 : Cut := ⟨32809,[(60131020892241743,61310060517579817),(330720614907329582,332489174345336692),(1768559438007110,3537118876014220),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324),(-8839014578456656,-6799241983428197),(-3229080932824647,-2172259759082421),(-2039772595028460,-1359848396685640),(-538180155470775,0)]⟩
def f32809 : AnnotatedLeaf := [⟨⟨14556184443622298,[0, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2489887904219351,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨55011521690086286,[0, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t32809 : CornerProof.Search := .done
def c32811 : Cut := ⟨32811,[(60131020892241743,61310060517579817),(331604894626333137,332489174345336692),(3537118876014220,5305678314021330),(-3399620991714099,-2719696793371279),(-2690900777353873,-2152720621883098),(-6119317785085377,-5439393586742557),(-4305441243766195,-3229080932824647),(-2039772595028460,-1359848396685640),(-1076360310941549,-538180155470775)]⟩
def f32811 : AnnotatedLeaf := [⟨⟨25825482822254085,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31424418690011517,[2, 7, 10, 1, 11, 3, 5, 0, 9]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 3 true) .terminal .terminal))⟩,⟨⟨14807692525662333,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩]
def t32811 : CornerProof.Search := .done
def cuts : List Cut := [c32724,c32725,c32726,c32730,c32740,c32742,c32757,c32768,c32773,c32774,c32776,c32784,c32792,c32794,c32795,c32801,c32809,c32811]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f32724,t32724,c32724.box),(f32725,t32725,c32725.box),(f32726,t32726,c32726.box),(f32730,t32730,c32730.box),(f32740,t32740,c32740.box),(f32742,t32742,c32742.box),(f32757,t32757,c32757.box),(f32768,t32768,c32768.box),(f32773,t32773,c32773.box),(f32774,t32774,c32774.box),(f32776,t32776,c32776.box),(f32784,t32784,c32784.box),(f32792,t32792,c32792.box),(f32794,t32794,c32794.box),(f32795,t32795,c32795.box),(f32801,t32801,c32801.box),(f32809,t32809,c32809.box),(f32811,t32811,c32811.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check32724 : FifthStrict.CornerKernel.rawCheck f32724 t32724 c32724.box = true := check_of_batch batchCheckOK 0 rfl
theorem area32724 : StrictCut c32724 := physical c32724 f32724 t32724 check32724
theorem check32725 : FifthStrict.CornerKernel.rawCheck f32725 t32725 c32725.box = true := check_of_batch batchCheckOK 1 rfl
theorem area32725 : StrictCut c32725 := physical c32725 f32725 t32725 check32725
theorem check32726 : FifthStrict.CornerKernel.rawCheck f32726 t32726 c32726.box = true := check_of_batch batchCheckOK 2 rfl
theorem area32726 : StrictCut c32726 := physical c32726 f32726 t32726 check32726
theorem check32730 : FifthStrict.CornerKernel.rawCheck f32730 t32730 c32730.box = true := check_of_batch batchCheckOK 3 rfl
theorem area32730 : StrictCut c32730 := physical c32730 f32730 t32730 check32730
theorem check32740 : FifthStrict.CornerKernel.rawCheck f32740 t32740 c32740.box = true := check_of_batch batchCheckOK 4 rfl
theorem area32740 : StrictCut c32740 := physical c32740 f32740 t32740 check32740
theorem check32742 : FifthStrict.CornerKernel.rawCheck f32742 t32742 c32742.box = true := check_of_batch batchCheckOK 5 rfl
theorem area32742 : StrictCut c32742 := physical c32742 f32742 t32742 check32742
theorem check32757 : FifthStrict.CornerKernel.rawCheck f32757 t32757 c32757.box = true := check_of_batch batchCheckOK 6 rfl
theorem area32757 : StrictCut c32757 := physical c32757 f32757 t32757 check32757
theorem check32768 : FifthStrict.CornerKernel.rawCheck f32768 t32768 c32768.box = true := check_of_batch batchCheckOK 7 rfl
theorem area32768 : StrictCut c32768 := physical c32768 f32768 t32768 check32768
theorem check32773 : FifthStrict.CornerKernel.rawCheck f32773 t32773 c32773.box = true := check_of_batch batchCheckOK 8 rfl
theorem area32773 : StrictCut c32773 := physical c32773 f32773 t32773 check32773
theorem check32774 : FifthStrict.CornerKernel.rawCheck f32774 t32774 c32774.box = true := check_of_batch batchCheckOK 9 rfl
theorem area32774 : StrictCut c32774 := physical c32774 f32774 t32774 check32774
theorem check32776 : FifthStrict.CornerKernel.rawCheck f32776 t32776 c32776.box = true := check_of_batch batchCheckOK 10 rfl
theorem area32776 : StrictCut c32776 := physical c32776 f32776 t32776 check32776
theorem check32784 : FifthStrict.CornerKernel.rawCheck f32784 t32784 c32784.box = true := check_of_batch batchCheckOK 11 rfl
theorem area32784 : StrictCut c32784 := physical c32784 f32784 t32784 check32784
theorem check32792 : FifthStrict.CornerKernel.rawCheck f32792 t32792 c32792.box = true := check_of_batch batchCheckOK 12 rfl
theorem area32792 : StrictCut c32792 := physical c32792 f32792 t32792 check32792
theorem check32794 : FifthStrict.CornerKernel.rawCheck f32794 t32794 c32794.box = true := check_of_batch batchCheckOK 13 rfl
theorem area32794 : StrictCut c32794 := physical c32794 f32794 t32794 check32794
theorem check32795 : FifthStrict.CornerKernel.rawCheck f32795 t32795 c32795.box = true := check_of_batch batchCheckOK 14 rfl
theorem area32795 : StrictCut c32795 := physical c32795 f32795 t32795 check32795
theorem check32801 : FifthStrict.CornerKernel.rawCheck f32801 t32801 c32801.box = true := check_of_batch batchCheckOK 15 rfl
theorem area32801 : StrictCut c32801 := physical c32801 f32801 t32801 check32801
theorem check32809 : FifthStrict.CornerKernel.rawCheck f32809 t32809 c32809.box = true := check_of_batch batchCheckOK 16 rfl
theorem area32809 : StrictCut c32809 := physical c32809 f32809 t32809 check32809
theorem check32811 : FifthStrict.CornerKernel.rawCheck f32811 t32811 c32811.box = true := check_of_batch batchCheckOK 17 rfl
theorem area32811 : StrictCut c32811 := physical c32811 f32811 t32811 check32811
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area32724
  · exact area32725
  · exact area32726
  · exact area32730
  · exact area32740
  · exact area32742
  · exact area32757
  · exact area32768
  · exact area32773
  · exact area32774
  · exact area32776
  · exact area32784
  · exact area32792
  · exact area32794
  · exact area32795
  · exact area32801
  · exact area32809
  · exact area32811
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0372
