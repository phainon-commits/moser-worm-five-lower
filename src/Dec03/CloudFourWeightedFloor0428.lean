import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0428
def c5569 : Cut := ⟨5569,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5569 : AnnotatedLeaf := [⟨⟨4898297332498661,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8622121238416889,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44306411332631088,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14230764134381295,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩]
def t5569 : CornerProof.Search := .done
def c5581 : Cut := ⟨5581,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5581 : AnnotatedLeaf := [⟨⟨4898297332498661,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨8622121238416889,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨44306411332631088,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨14230764134381295,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,.terminal⟩]
def t5581 : CornerProof.Search := .done
def c5582 : Cut := ⟨5582,[(70742377520284405,75458536021636699),(343984810692382908,344869090411386463),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-8072702332061615,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5582 : AnnotatedLeaf := [⟨⟨4898297332498661,[0, 9, 6, 2, 10, 1, 3, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8622121238416889,[0, 9, 6, 2, 7, 1, 11, 3, 5, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨44306411332631088,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨14230764134381295,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t5582 : CornerProof.Search := .done
def c5595 : Cut := ⟨5595,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8678896209392907),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5595 : AnnotatedLeaf := [⟨⟨23540571633185169,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9196586139480650,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨36578790080228538,[2, 7, 10, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2741646185033577,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5595 : CornerProof.Search := .done
def c5603 : Cut := ⟨5603,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5603 : AnnotatedLeaf := [⟨⟨19935125167731547,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨2395556587288359,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17469579399642119,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32257332883265909,[0, 9, 6, 2, 7, 10, 1, 11, 8, 12, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5603 : CornerProof.Search := .done
def c5604 : Cut := ⟨5604,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5604 : AnnotatedLeaf := [⟨⟨15504993389076889,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨33500939768161557,[0, 9, 6, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨4865027553562843,[2, 7, 10, 1, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩,⟨⟨18186633327126646,[0, 9, 6, 2, 7, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5604 : CornerProof.Search := .done
def c5609 : Cut := ⟨5609,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-15638256561884852),(-9687242798473938,-9149062643003164),(-16318180760227671,-13598483966856393),(-10763603109415486,-8678896209392907),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5609 : AnnotatedLeaf := [⟨⟨23540571633185169,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9196586139480650,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨36578790080228538,[2, 7, 10, 1, 11, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2741646185033577,[0, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩]
def t5609 : CornerProof.Search := .done
def c5623 : Cut := ⟨5623,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5623 : AnnotatedLeaf := [⟨⟨18564595421680087,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨5616136597513974,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15054627718284917,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨32822234300448956,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5623 : CornerProof.Search := .done
def c5626 : Cut := ⟨5626,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5626 : AnnotatedLeaf := [⟨⟨17915853768854812,[6, 2, 10, 1, 5, 12, 0]⟩,.terminal⟩,⟨⟨2495854849466443,[0, 6, 2, 1, 5, 12]⟩,.terminal⟩,⟨⟨15695705181293130,[0, 6, 2, 7, 1, 3, 5, 12]⟩,.terminal⟩,⟨⟨35950180238313549,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5626 : CornerProof.Search := .done
def c5627 : Cut := ⟨5627,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5627 : AnnotatedLeaf := [⟨⟨11264872327536211,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14038511433030643,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨29741816945409212,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17012393331951869,[0, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5627 : CornerProof.Search := .done
def c5628 : Cut := ⟨5628,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5628 : AnnotatedLeaf := [⟨⟨9679739575642215,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33429266678572803,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14515904089924004,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14432683693788911,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t5628 : CornerProof.Search := .done
def c5629 : Cut := ⟨5629,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5629 : AnnotatedLeaf := [⟨⟨6696091147942225,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨9145829860250074,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16184350512848386,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨40031322516887249,[0, 9, 6, 2, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩]
def t5629 : CornerProof.Search := .done
def c5630 : Cut := ⟨5630,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5630 : AnnotatedLeaf := [⟨⟨6696091147942225,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) .terminal)⟩,⟨⟨9145829860250074,[0, 9, 6, 2, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨16184350512848386,[0, 9, 6, 2, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40031322516887249,[0, 9, 6, 2, 1, 4, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t5630 : CornerProof.Search := .done
def c5632 : Cut := ⟨5632,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5632 : AnnotatedLeaf := [⟨⟨9679739575642215,[0, 6, 2, 10, 1, 11, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨33429266678572803,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14515904089924004,[0, 6, 2, 10, 1, 11, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14432683693788911,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t5632 : CornerProof.Search := .done
def c5633 : Cut := ⟨5633,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5633 : AnnotatedLeaf := [⟨⟨21923175164033153,[6, 2, 10, 1, 4, 12, 0]⟩,.terminal⟩,⟨⟨28345927279453860,[0, 6, 2, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9443120965303067,[0, 6, 2, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨12345370629137854,[6, 2, 10, 1, 11, 8, 5, 12, 0]⟩,.terminal⟩]
def t5633 : CornerProof.Search := .done
def c5637 : Cut := ⟨5637,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5637 : AnnotatedLeaf := [⟨⟨36740280479214479,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨521150351405076,[0, 6, 2, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨17318918698577721,[0, 9, 6, 2, 1, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨17477244508730659,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5637 : CornerProof.Search := .done
def c5638 : Cut := ⟨5638,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f5638 : AnnotatedLeaf := [⟨⟨5941777042704763,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨26825317994152836,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16137816999471034,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23152682001599301,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t5638 : CornerProof.Search := .done
def c5641 : Cut := ⟨5641,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]⟩
def f5641 : AnnotatedLeaf := [⟨⟨18938478118910414,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨10611809669679920,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨42170373442749279,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨336932806588321,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t5641 : CornerProof.Search := .done
def cuts : List Cut := [c5569,c5581,c5582,c5595,c5603,c5604,c5609,c5623,c5626,c5627,c5628,c5629,c5630,c5632,c5633,c5637,c5638,c5641]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5569,t5569,c5569.box),(f5581,t5581,c5581.box),(f5582,t5582,c5582.box),(f5595,t5595,c5595.box),(f5603,t5603,c5603.box),(f5604,t5604,c5604.box),(f5609,t5609,c5609.box),(f5623,t5623,c5623.box),(f5626,t5626,c5626.box),(f5627,t5627,c5627.box),(f5628,t5628,c5628.box),(f5629,t5629,c5629.box),(f5630,t5630,c5630.box),(f5632,t5632,c5632.box),(f5633,t5633,c5633.box),(f5637,t5637,c5637.box),(f5638,t5638,c5638.box),(f5641,t5641,c5641.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5569 : FifthStrict.CornerKernel.rawCheck f5569 t5569 c5569.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5569 : StrictCut c5569 := physical c5569 f5569 t5569 check5569
theorem check5581 : FifthStrict.CornerKernel.rawCheck f5581 t5581 c5581.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5581 : StrictCut c5581 := physical c5581 f5581 t5581 check5581
theorem check5582 : FifthStrict.CornerKernel.rawCheck f5582 t5582 c5582.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5582 : StrictCut c5582 := physical c5582 f5582 t5582 check5582
theorem check5595 : FifthStrict.CornerKernel.rawCheck f5595 t5595 c5595.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5595 : StrictCut c5595 := physical c5595 f5595 t5595 check5595
theorem check5603 : FifthStrict.CornerKernel.rawCheck f5603 t5603 c5603.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5603 : StrictCut c5603 := physical c5603 f5603 t5603 check5603
theorem check5604 : FifthStrict.CornerKernel.rawCheck f5604 t5604 c5604.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5604 : StrictCut c5604 := physical c5604 f5604 t5604 check5604
theorem check5609 : FifthStrict.CornerKernel.rawCheck f5609 t5609 c5609.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5609 : StrictCut c5609 := physical c5609 f5609 t5609 check5609
theorem check5623 : FifthStrict.CornerKernel.rawCheck f5623 t5623 c5623.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5623 : StrictCut c5623 := physical c5623 f5623 t5623 check5623
theorem check5626 : FifthStrict.CornerKernel.rawCheck f5626 t5626 c5626.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5626 : StrictCut c5626 := physical c5626 f5626 t5626 check5626
theorem check5627 : FifthStrict.CornerKernel.rawCheck f5627 t5627 c5627.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5627 : StrictCut c5627 := physical c5627 f5627 t5627 check5627
theorem check5628 : FifthStrict.CornerKernel.rawCheck f5628 t5628 c5628.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5628 : StrictCut c5628 := physical c5628 f5628 t5628 check5628
theorem check5629 : FifthStrict.CornerKernel.rawCheck f5629 t5629 c5629.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5629 : StrictCut c5629 := physical c5629 f5629 t5629 check5629
theorem check5630 : FifthStrict.CornerKernel.rawCheck f5630 t5630 c5630.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5630 : StrictCut c5630 := physical c5630 f5630 t5630 check5630
theorem check5632 : FifthStrict.CornerKernel.rawCheck f5632 t5632 c5632.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5632 : StrictCut c5632 := physical c5632 f5632 t5632 check5632
theorem check5633 : FifthStrict.CornerKernel.rawCheck f5633 t5633 c5633.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5633 : StrictCut c5633 := physical c5633 f5633 t5633 check5633
theorem check5637 : FifthStrict.CornerKernel.rawCheck f5637 t5637 c5637.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5637 : StrictCut c5637 := physical c5637 f5637 t5637 check5637
theorem check5638 : FifthStrict.CornerKernel.rawCheck f5638 t5638 c5638.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5638 : StrictCut c5638 := physical c5638 f5638 t5638 check5638
theorem check5641 : FifthStrict.CornerKernel.rawCheck f5641 t5641 c5641.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5641 : StrictCut c5641 := physical c5641 f5641 t5641 check5641
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5569
  · exact area5581
  · exact area5582
  · exact area5595
  · exact area5603
  · exact area5604
  · exact area5609
  · exact area5623
  · exact area5626
  · exact area5627
  · exact area5628
  · exact area5629
  · exact area5630
  · exact area5632
  · exact area5633
  · exact area5637
  · exact area5638
  · exact area5641
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0428
