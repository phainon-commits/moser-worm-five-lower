import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0429
def c5645 : Cut := ⟨5645,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]⟩
def f5645 : AnnotatedLeaf := [⟨⟨18938478118910414,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10611809669679920,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨42170373442749279,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨336932806588321,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩]
def t5645 : CornerProof.Search := .done
def c5648 : Cut := ⟨5648,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5648 : AnnotatedLeaf := [⟨⟨15496384812423757,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7348999892083622,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33925589797943306,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨15286619535477249,[0, 6, 2, 10, 1, 11, 8, 5]⟩,(.rotate 1 .terminal)⟩]
def t5648 : CornerProof.Search := .done
def c5649 : Cut := ⟨5649,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-6799241983428197,-5439393586742557),(-6458161865649292,-5381801554707744),(-10878787173485114,-9518938776799475),(-7534522176590841,-6996342021120067),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5649 : AnnotatedLeaf := [⟨⟨15496384812423757,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨7348999892083622,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨33925589797943306,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨15286619535477249,[0, 6, 2, 10, 1, 11, 8, 5]⟩,.terminal⟩]
def t5649 : CornerProof.Search := .done
def c5650 : Cut := ⟨5650,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-10198862975142295,-9858900875970885),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5650 : AnnotatedLeaf := [⟨⟨5941777042704763,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨26825317994152836,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨16137816999471034,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨23152682001599301,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩]
def t5650 : CornerProof.Search := .done
def c5651 : Cut := ⟨5651,[(68384298269608258,70742377520284405),(341331971535372243,343100530973379353),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(-6458161865649292,-5381801554707744),(-9858900875970885,-9518938776799475),(-7534522176590841,-6996342021120067),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]⟩
def f5651 : AnnotatedLeaf := [⟨⟨5941777042704763,[0, 9, 6, 2, 10, 1, 5]⟩,.terminal⟩,⟨⟨26825317994152836,[0, 9, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨16137816999471034,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨23152682001599301,[0, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.rotate 2 .terminal)⟩]
def t5651 : CornerProof.Search := .done
def c5658 : Cut := ⟨5658,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5658 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5658 : CornerProof.Search := .done
def c5659 : Cut := ⟨5659,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5659 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5659 : CornerProof.Search := .done
def c5669 : Cut := ⟨5669,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,-1076360310941549)]⟩
def f5669 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5669 : CornerProof.Search := .done
def c5670 : Cut := ⟨5670,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f5670 : AnnotatedLeaf := [⟨⟨2152188908896691,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1525165486972041,[12, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨51530164526461469,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.rotate 6 .terminal)⟩,⟨⟨16850075115597733,[0, 9, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5670 : CornerProof.Search := .done
def c5671 : Cut := ⟨5671,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]⟩
def f5671 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5671 : CornerProof.Search := .done
def c5672 : Cut := ⟨5672,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-1076360310941549,0)]⟩
def f5672 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5672 : CornerProof.Search := .done
def c5673 : Cut := ⟨5673,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f5673 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5673 : CornerProof.Search := .done
def c5674 : Cut := ⟨5674,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8610882487532389,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f5674 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5674 : CornerProof.Search := .done
def c5675 : Cut := ⟨5675,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-8583976181918627,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f5675 : AnnotatedLeaf := [⟨⟨2785262643919472,[9, 6, 2, 7, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨1547645293036408,[12, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨50939909593876267,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.rotate 5 .terminal)⟩,⟨⟨16784776507095786,[9, 6, 2, 7, 1, 3, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t5675 : CornerProof.Search := .done
def c5677 : Cut := ⟨5677,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5677 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5677 : CornerProof.Search := .done
def c5678 : Cut := ⟨5678,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5678 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5678 : CornerProof.Search := .done
def c5679 : Cut := ⟨5679,[(70742377520284405,73100456770960552),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-5439393586742557,-4079545190056918),(-7534522176590841,-6458161865649292),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f5679 : AnnotatedLeaf := [⟨⟨22109108594411842,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22079010785930643,[0, 6, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5061423038202556,[0, 9, 6, 2, 7, 10, 1, 11, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22808051619382893,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5679 : CornerProof.Search := .done
def c5720 : Cut := ⟨5720,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-8610882487532389,-7534522176590841),(-13598483966856393,-12238635570170754),(-9687242798473938,-9149062643003164),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549)]⟩
def f5720 : AnnotatedLeaf := [⟨⟨19785447185668110,[6, 2, 7, 1, 5, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨29810726343094713,[6, 2, 7, 1, 8, 12, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨10665308253859129,[6, 2, 7, 10, 1, 3, 5, 12, 0, 9]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨11796112255305982,[6, 2, 7, 10, 1, 8, 4, 0, 9]⟩,(.rotate 7 .terminal)⟩]
def t5720 : CornerProof.Search := .done
def cuts : List Cut := [c5645,c5648,c5649,c5650,c5651,c5658,c5659,c5669,c5670,c5671,c5672,c5673,c5674,c5675,c5677,c5678,c5679,c5720]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5645,t5645,c5645.box),(f5648,t5648,c5648.box),(f5649,t5649,c5649.box),(f5650,t5650,c5650.box),(f5651,t5651,c5651.box),(f5658,t5658,c5658.box),(f5659,t5659,c5659.box),(f5669,t5669,c5669.box),(f5670,t5670,c5670.box),(f5671,t5671,c5671.box),(f5672,t5672,c5672.box),(f5673,t5673,c5673.box),(f5674,t5674,c5674.box),(f5675,t5675,c5675.box),(f5677,t5677,c5677.box),(f5678,t5678,c5678.box),(f5679,t5679,c5679.box),(f5720,t5720,c5720.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5645 : FifthStrict.CornerKernel.rawCheck f5645 t5645 c5645.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5645 : StrictCut c5645 := physical c5645 f5645 t5645 check5645
theorem check5648 : FifthStrict.CornerKernel.rawCheck f5648 t5648 c5648.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5648 : StrictCut c5648 := physical c5648 f5648 t5648 check5648
theorem check5649 : FifthStrict.CornerKernel.rawCheck f5649 t5649 c5649.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5649 : StrictCut c5649 := physical c5649 f5649 t5649 check5649
theorem check5650 : FifthStrict.CornerKernel.rawCheck f5650 t5650 c5650.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5650 : StrictCut c5650 := physical c5650 f5650 t5650 check5650
theorem check5651 : FifthStrict.CornerKernel.rawCheck f5651 t5651 c5651.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5651 : StrictCut c5651 := physical c5651 f5651 t5651 check5651
theorem check5658 : FifthStrict.CornerKernel.rawCheck f5658 t5658 c5658.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5658 : StrictCut c5658 := physical c5658 f5658 t5658 check5658
theorem check5659 : FifthStrict.CornerKernel.rawCheck f5659 t5659 c5659.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5659 : StrictCut c5659 := physical c5659 f5659 t5659 check5659
theorem check5669 : FifthStrict.CornerKernel.rawCheck f5669 t5669 c5669.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5669 : StrictCut c5669 := physical c5669 f5669 t5669 check5669
theorem check5670 : FifthStrict.CornerKernel.rawCheck f5670 t5670 c5670.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5670 : StrictCut c5670 := physical c5670 f5670 t5670 check5670
theorem check5671 : FifthStrict.CornerKernel.rawCheck f5671 t5671 c5671.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5671 : StrictCut c5671 := physical c5671 f5671 t5671 check5671
theorem check5672 : FifthStrict.CornerKernel.rawCheck f5672 t5672 c5672.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5672 : StrictCut c5672 := physical c5672 f5672 t5672 check5672
theorem check5673 : FifthStrict.CornerKernel.rawCheck f5673 t5673 c5673.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5673 : StrictCut c5673 := physical c5673 f5673 t5673 check5673
theorem check5674 : FifthStrict.CornerKernel.rawCheck f5674 t5674 c5674.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5674 : StrictCut c5674 := physical c5674 f5674 t5674 check5674
theorem check5675 : FifthStrict.CornerKernel.rawCheck f5675 t5675 c5675.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5675 : StrictCut c5675 := physical c5675 f5675 t5675 check5675
theorem check5677 : FifthStrict.CornerKernel.rawCheck f5677 t5677 c5677.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5677 : StrictCut c5677 := physical c5677 f5677 t5677 check5677
theorem check5678 : FifthStrict.CornerKernel.rawCheck f5678 t5678 c5678.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5678 : StrictCut c5678 := physical c5678 f5678 t5678 check5678
theorem check5679 : FifthStrict.CornerKernel.rawCheck f5679 t5679 c5679.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5679 : StrictCut c5679 := physical c5679 f5679 t5679 check5679
theorem check5720 : FifthStrict.CornerKernel.rawCheck f5720 t5720 c5720.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5720 : StrictCut c5720 := physical c5720 f5720 t5720 check5720
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5645
  · exact area5648
  · exact area5649
  · exact area5650
  · exact area5651
  · exact area5658
  · exact area5659
  · exact area5669
  · exact area5670
  · exact area5671
  · exact area5672
  · exact area5673
  · exact area5674
  · exact area5675
  · exact area5677
  · exact area5678
  · exact area5679
  · exact area5720
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0429
