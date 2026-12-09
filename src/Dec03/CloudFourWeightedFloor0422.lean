import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0422
def c4771 : Cut := ⟨4771,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4771 : AnnotatedLeaf := [⟨⟨13024668088542130,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1353988204764113,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22866869590073126,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34812068154548565,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t4771 : CornerProof.Search := .done
def c4772 : Cut := ⟨4772,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4772 : AnnotatedLeaf := [⟨⟨13024668088542130,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1353988204764113,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22866869590073126,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34812068154548565,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩]
def t4772 : CornerProof.Search := .done
def c4773 : Cut := ⟨4773,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-7534522176590841,-6458161865649292),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4773 : AnnotatedLeaf := [⟨⟨6796278225352897,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17513535053921948,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9593892194991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47738186866458098,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4773 : CornerProof.Search := .done
def c4776 : Cut := ⟨4776,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4776 : AnnotatedLeaf := [⟨⟨6796278225352897,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17513535053921948,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9593892194991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47738186866458098,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4776 : CornerProof.Search := .done
def c4777 : Cut := ⟨4777,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f4777 : AnnotatedLeaf := [⟨⟨6796278225352897,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨17513535053921948,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨9593892194991,[0, 9, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨47738186866458098,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4777 : CornerProof.Search := .done
def c4779 : Cut := ⟨4779,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-1076360310941549,0)]⟩
def f4779 : AnnotatedLeaf := [⟨⟨14212182498491547,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6589062771842501,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17530507482108107,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨33725841285485779,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t4779 : CornerProof.Search := .done
def c4782 : Cut := ⟨4782,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f4782 : AnnotatedLeaf := [⟨⟨13024668088542130,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨1353988204764113,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨22866869590073126,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34812068154548565,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.rotate 1 .terminal)⟩]
def t4782 : CornerProof.Search := .done
def c4783 : Cut := ⟨4783,[(70742377520284405,73100456770960552),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-1076360310941549,0)]⟩
def f4783 : AnnotatedLeaf := [⟨⟨13024668088542130,[0, 6, 2, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨1353988204764113,[0, 6, 2, 7, 10, 1, 11, 3, 4]⟩,.terminal⟩,⟨⟨22866869590073126,[0, 6, 2, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨34812068154548565,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,.terminal⟩]
def t4783 : CornerProof.Search := .done
def c4788 : Cut := ⟨4788,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(0,3537118876014220),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4788 : AnnotatedLeaf := [⟨⟨20968819168436922,[0, 8, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨6450835986236237,[0, 2, 5, 10, 1, 11, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9785865217187481,[0, 8, 10, 1, 4, 7, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨34852073666067294,[0, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t4788 : CornerProof.Search := .done
def c4794 : Cut := ⟨4794,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(3537118876014220,7074237752028440),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4794 : AnnotatedLeaf := [⟨⟨21090798119509138,[9, 8, 3, 10, 1, 4, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨7598736445632927,[4, 12, 0, 8, 10, 1, 6]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩,⟨⟨31077404552701617,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12290654920084252,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t4794 : CornerProof.Search := .done
def c4805 : Cut := ⟨4805,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,0),(4305441243766194,5381801554707742),(-5439393586742557,-2719696793371279),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4805 : AnnotatedLeaf := [⟨⟨27613944954612402,[8, 5, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨10556559653621777,[8, 3, 1, 11, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨19355090843811910,[8, 10, 1, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14531998585881845,[2, 3, 1, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t4805 : CornerProof.Search := .done
def c4809 : Cut := ⟨4809,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(7074237752028440,10611356628042660),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4809 : AnnotatedLeaf := [⟨⟨2815589673238255,[4, 0, 9, 8, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨12572704568680065,[2, 5, 1, 6, 4, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨33554179017166561,[8, 5, 1, 6, 4, 7, 12, 0, 9]⟩,(.rotate 1 .terminal)⟩,⟨⟨23115120778843053,[4, 7, 0, 9, 8, 3, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4809 : CornerProof.Search := .done
def c4816 : Cut := ⟨4816,[(4716158501352293,9432317002704587),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-2719696793371279,0),(4305441243766194,5381801554707742),(-2719696793371279,0),(5381801554707742,6458161865649291),(-5439393586742557,-2719696793371279),(0,2152720621883097)]⟩
def f4816 : AnnotatedLeaf := [⟨⟨2815589673238255,[4, 0, 9, 8, 5, 1, 6]⟩,(.rotate 1 .terminal)⟩,⟨⟨12572704568680065,[2, 5, 1, 6, 4, 7, 12, 0, 9]⟩,.terminal⟩,⟨⟨33554179017166561,[8, 5, 1, 6, 4, 7, 12, 0, 9]⟩,.terminal⟩,⟨⟨23115120778843053,[4, 7, 0, 9, 8, 3, 1, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩]
def t4816 : CornerProof.Search := .done
def c4833 : Cut := ⟨4833,[(61310060517579817,63668139768255964),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(9518938776799473,10878787173485113),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]⟩
def f4833 : AnnotatedLeaf := [⟨⟨9243852822692987,[0, 8, 10, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨25462788658652219,[0, 2, 10, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨8585221841546759,[0, 9, 8, 10, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨28765730715035968,[0, 9, 8, 10, 3, 6, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t4833 : CornerProof.Search := .done
def c4836 : Cut := ⟨4836,[(63668139768255964,66026219018932111),(205152894808824767,208690013684838987),(3537118876014220,7074237752028440),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f4836 : AnnotatedLeaf := [⟨⟨9913895276776626,[0, 7, 2, 10, 3, 1, 6, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6949592927605702,[0, 9, 7, 2, 10, 3, 1, 11, 6, 12]⟩,(.cut 3 8 true (.side 10 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨23618572177291375,[2, 10, 3, 6, 12, 0, 7]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨31575533656254230,[0, 9, 8, 3, 1, 11, 6, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal .terminal)⟩]
def t4836 : CornerProof.Search := .done
def c4873 : Cut := ⟨4873,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8692423581521647),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4873 : AnnotatedLeaf := [⟨⟨22531484364095024,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5851512512266083,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨9648914787744410,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34025682373822416,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4873 : CornerProof.Search := .done
def c4879 : Cut := ⟨4879,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f4879 : AnnotatedLeaf := [⟨⟨22531484364095024,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5851512512266083,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨9648914787744410,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨34025682373822416,[0, 9, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t4879 : CornerProof.Search := .done
def c4884 : Cut := ⟨4884,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4884 : AnnotatedLeaf := [⟨⟨18614518075751068,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15145009414371502,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨8611167115028838,[0, 9, 6, 2, 7, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨29686899432776527,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4884 : CornerProof.Search := .done
def cuts : List Cut := [c4771,c4772,c4773,c4776,c4777,c4779,c4782,c4783,c4788,c4794,c4805,c4809,c4816,c4833,c4836,c4873,c4879,c4884]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f4771,t4771,c4771.box),(f4772,t4772,c4772.box),(f4773,t4773,c4773.box),(f4776,t4776,c4776.box),(f4777,t4777,c4777.box),(f4779,t4779,c4779.box),(f4782,t4782,c4782.box),(f4783,t4783,c4783.box),(f4788,t4788,c4788.box),(f4794,t4794,c4794.box),(f4805,t4805,c4805.box),(f4809,t4809,c4809.box),(f4816,t4816,c4816.box),(f4833,t4833,c4833.box),(f4836,t4836,c4836.box),(f4873,t4873,c4873.box),(f4879,t4879,c4879.box),(f4884,t4884,c4884.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check4771 : FifthStrict.CornerKernel.rawCheck f4771 t4771 c4771.box = true := check_of_batch batchCheckOK 0 rfl
theorem area4771 : StrictCut c4771 := physical c4771 f4771 t4771 check4771
theorem check4772 : FifthStrict.CornerKernel.rawCheck f4772 t4772 c4772.box = true := check_of_batch batchCheckOK 1 rfl
theorem area4772 : StrictCut c4772 := physical c4772 f4772 t4772 check4772
theorem check4773 : FifthStrict.CornerKernel.rawCheck f4773 t4773 c4773.box = true := check_of_batch batchCheckOK 2 rfl
theorem area4773 : StrictCut c4773 := physical c4773 f4773 t4773 check4773
theorem check4776 : FifthStrict.CornerKernel.rawCheck f4776 t4776 c4776.box = true := check_of_batch batchCheckOK 3 rfl
theorem area4776 : StrictCut c4776 := physical c4776 f4776 t4776 check4776
theorem check4777 : FifthStrict.CornerKernel.rawCheck f4777 t4777 c4777.box = true := check_of_batch batchCheckOK 4 rfl
theorem area4777 : StrictCut c4777 := physical c4777 f4777 t4777 check4777
theorem check4779 : FifthStrict.CornerKernel.rawCheck f4779 t4779 c4779.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4779 : StrictCut c4779 := physical c4779 f4779 t4779 check4779
theorem check4782 : FifthStrict.CornerKernel.rawCheck f4782 t4782 c4782.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4782 : StrictCut c4782 := physical c4782 f4782 t4782 check4782
theorem check4783 : FifthStrict.CornerKernel.rawCheck f4783 t4783 c4783.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4783 : StrictCut c4783 := physical c4783 f4783 t4783 check4783
theorem check4788 : FifthStrict.CornerKernel.rawCheck f4788 t4788 c4788.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4788 : StrictCut c4788 := physical c4788 f4788 t4788 check4788
theorem check4794 : FifthStrict.CornerKernel.rawCheck f4794 t4794 c4794.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4794 : StrictCut c4794 := physical c4794 f4794 t4794 check4794
theorem check4805 : FifthStrict.CornerKernel.rawCheck f4805 t4805 c4805.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4805 : StrictCut c4805 := physical c4805 f4805 t4805 check4805
theorem check4809 : FifthStrict.CornerKernel.rawCheck f4809 t4809 c4809.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4809 : StrictCut c4809 := physical c4809 f4809 t4809 check4809
theorem check4816 : FifthStrict.CornerKernel.rawCheck f4816 t4816 c4816.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4816 : StrictCut c4816 := physical c4816 f4816 t4816 check4816
theorem check4833 : FifthStrict.CornerKernel.rawCheck f4833 t4833 c4833.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4833 : StrictCut c4833 := physical c4833 f4833 t4833 check4833
theorem check4836 : FifthStrict.CornerKernel.rawCheck f4836 t4836 c4836.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4836 : StrictCut c4836 := physical c4836 f4836 t4836 check4836
theorem check4873 : FifthStrict.CornerKernel.rawCheck f4873 t4873 c4873.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4873 : StrictCut c4873 := physical c4873 f4873 t4873 check4873
theorem check4879 : FifthStrict.CornerKernel.rawCheck f4879 t4879 c4879.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4879 : StrictCut c4879 := physical c4879 f4879 t4879 check4879
theorem check4884 : FifthStrict.CornerKernel.rawCheck f4884 t4884 c4884.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4884 : StrictCut c4884 := physical c4884 f4884 t4884 check4884
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area4771
  · exact area4772
  · exact area4773
  · exact area4776
  · exact area4777
  · exact area4779
  · exact area4782
  · exact area4783
  · exact area4788
  · exact area4794
  · exact area4805
  · exact area4809
  · exact area4816
  · exact area4833
  · exact area4836
  · exact area4873
  · exact area4879
  · exact area4884
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0422
