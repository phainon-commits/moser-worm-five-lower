import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0606
def c5150 : Cut := ⟨5150,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f5150 : AnnotatedLeaf := [⟨⟨3789839618601103,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17210204216002723,[0, 6, 2, 7, 3, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨5075334487444276,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24332830636561398,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21649385079318433,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5150 : CornerProof.Search := .done
def c5156 : Cut := ⟨5156,[(66026219018932111,70742377520284405),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-9687242798473938,-8610882487532389),(4079545190056917,5439393586742556),(-2152720621883098,0)]⟩
def f5156 : AnnotatedLeaf := [⟨⟨3789839618601103,[0, 6, 2, 7, 10, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨17210204216002723,[0, 6, 2, 7, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5075334487444276,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨24332830636561398,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21649385079318433,[0, 9, 6, 2, 7, 10, 1, 3, 4, 5, 12]⟩,(.cut 2 8 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t5156 : CornerProof.Search := .done
def c5205 : Cut := ⟨5205,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-6458161865649292),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5205 : AnnotatedLeaf := [⟨⟨8910580532634279,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24570775355637353,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4047249224563448,[6, 2, 7, 1, 8, 5, 12, 9]⟩,.terminal⟩,⟨⟨17646527108391671,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16882461816701182,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5205 : CornerProof.Search := .done
def c5208 : Cut := ⟨5208,[(70742377520284405,71921417145622478),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-12238635570170754,-11558711371827934),(-8610882487532389,-7534522176590841),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5208 : AnnotatedLeaf := [⟨⟨8910580532634279,[0, 6, 2, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨24570775355637353,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨4047249224563448,[6, 2, 7, 1, 8, 5, 12, 9]⟩,.terminal⟩,⟨⟨17646527108391671,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨16882461816701182,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t5208 : CornerProof.Search := .done
def c5236 : Cut := ⟨5236,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5236 : AnnotatedLeaf := [⟨⟨3078583240278297,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6668794492976674,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19499643133108648,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨17354232468055733,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25456340703508583,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t5236 : CornerProof.Search := .done
def c5237 : Cut := ⟨5237,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f5237 : AnnotatedLeaf := [⟨⟨3078583240278297,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6668794492976674,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19499643133108648,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17354232468055733,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25456340703508583,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t5237 : CornerProof.Search := .done
def c5242 : Cut := ⟨5242,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5242 : AnnotatedLeaf := [⟨⟨3078583240278297,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6668794492976674,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19499643133108648,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 1 7 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨17354232468055733,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25456340703508583,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t5242 : CornerProof.Search := .done
def c5243 : Cut := ⟨5243,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-15298294462713442),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f5243 : AnnotatedLeaf := [⟨⟨3078583240278297,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6668794492976674,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨19499643133108648,[0, 9, 6, 2, 7, 1, 11, 8, 5, 12, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨17354232468055733,[2, 7, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩,⟨⟨25456340703508583,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t5243 : CornerProof.Search := .done
def c5259 : Cut := ⟨5259,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9069763260764422),(-2719696793371279,-1359848396685640),(-2152720621883098,-341057960068737)]⟩
def f5259 : AnnotatedLeaf := [⟨⟨12249057296025254,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨5407493401631589,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11888373657586752,[0, 6, 2, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨26272703765847543,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨16239965916836795,[2, 10, 1, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩]
def t5259 : CornerProof.Search := .done
def c5260 : Cut := ⟨5260,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-16318180760227671,-13598483966856393),(-10763603109415486,-9000410708806678),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f5260 : AnnotatedLeaf := [⟨⟨11654954046110133,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4306446307394281,[0, 9, 6, 2, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32908797121075516,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨18716761407281780,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4470635156066224,[0, 9, 6, 2, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t5260 : CornerProof.Search := .done
def c5264 : Cut := ⟨5264,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-14958332363542032,-13598483966856393),(-10763603109415486,-9052030607447629),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5264 : AnnotatedLeaf := [⟨⟨15030283765684859,[0, 9, 6, 2, 1, 11, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨17023848687952593,[0, 9, 6, 2, 10, 1, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10182967474045725,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨14368318680324461,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15452175429920295,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t5264 : CornerProof.Search := .done
def c5269 : Cut := ⟨5269,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5269 : AnnotatedLeaf := [⟨⟨11079639502300117,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩,⟨⟨2429988155677878,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33759505872844359,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3998504283856672,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20789956223248909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t5269 : CornerProof.Search := .done
def c5270 : Cut := ⟨5270,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f5270 : AnnotatedLeaf := [⟨⟨11079639502300117,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨2429988155677878,[2, 7, 1, 12, 0, 9, 6]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩,⟨⟨33759505872844359,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3998504283856672,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20789956223248909,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5270 : CornerProof.Search := .done
def c5272 : Cut := ⟨5272,[(70742377520284405,75458536021636699),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-12918559768513574,-12238635570170754),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f5272 : AnnotatedLeaf := [⟨⟨22433965773230581,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨907333154374784,[0, 6, 2, 7, 10, 1, 3, 12]⟩,.terminal⟩,⟨⟨233875098949612,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44619452534942487,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨3862967476430470,[0, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t5272 : CornerProof.Search := .done
def c5301 : Cut := ⟨5301,[(73100456770960552,75458536021636699),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-15638256561884852,-14958332363542032),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f5301 : AnnotatedLeaf := [⟨⟨32647300655863831,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨23963445514906827,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨1864932823473966,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8900345697060495,[2, 7, 10, 1, 8, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨4681569346622815,[2, 7, 10, 1, 3, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t5301 : CornerProof.Search := .done
def c5322 : Cut := ⟨5322,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f5322 : AnnotatedLeaf := [⟨⟨13907379740402240,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨8691234847392804,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨20717963625160803,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨22965903025303063,[0, 6, 2, 7, 10, 1, 11, 8, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨5775112799669024,[0, 9, 6, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t5322 : CornerProof.Search := .done
def c5324 : Cut := ⟨5324,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f5324 : AnnotatedLeaf := [⟨⟨16940569853108794,[0, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨17034442091014298,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1895729660809294,[2, 7, 10, 1, 4, 0, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨3422033944471207,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨32764818488524341,[0, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t5324 : CornerProof.Search := .done
def c5326 : Cut := ⟨5326,[(66026219018932111,70742377520284405),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-10763603109415486,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f5326 : AnnotatedLeaf := [⟨⟨2210935663875962,[0, 9, 6, 2, 7, 10, 1, 8, 5, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨23247670627903107,[2, 7, 10, 1, 4, 0, 9, 6]⟩,(.rotate 4 .terminal)⟩,⟨⟨1398821286853007,[0, 9, 6, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3177699905107930,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨42022466554187927,[0, 9, 6, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t5326 : CornerProof.Search := .done
def cuts : List Cut := [c5150,c5156,c5205,c5208,c5236,c5237,c5242,c5243,c5259,c5260,c5264,c5269,c5270,c5272,c5301,c5322,c5324,c5326]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f5150,t5150,c5150.box),(f5156,t5156,c5156.box),(f5205,t5205,c5205.box),(f5208,t5208,c5208.box),(f5236,t5236,c5236.box),(f5237,t5237,c5237.box),(f5242,t5242,c5242.box),(f5243,t5243,c5243.box),(f5259,t5259,c5259.box),(f5260,t5260,c5260.box),(f5264,t5264,c5264.box),(f5269,t5269,c5269.box),(f5270,t5270,c5270.box),(f5272,t5272,c5272.box),(f5301,t5301,c5301.box),(f5322,t5322,c5322.box),(f5324,t5324,c5324.box),(f5326,t5326,c5326.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check5150 : FifthStrict.CornerKernel.rawCheck f5150 t5150 c5150.box = true := check_of_batch batchCheckOK 0 rfl
theorem area5150 : StrictCut c5150 := physical c5150 f5150 t5150 check5150
theorem check5156 : FifthStrict.CornerKernel.rawCheck f5156 t5156 c5156.box = true := check_of_batch batchCheckOK 1 rfl
theorem area5156 : StrictCut c5156 := physical c5156 f5156 t5156 check5156
theorem check5205 : FifthStrict.CornerKernel.rawCheck f5205 t5205 c5205.box = true := check_of_batch batchCheckOK 2 rfl
theorem area5205 : StrictCut c5205 := physical c5205 f5205 t5205 check5205
theorem check5208 : FifthStrict.CornerKernel.rawCheck f5208 t5208 c5208.box = true := check_of_batch batchCheckOK 3 rfl
theorem area5208 : StrictCut c5208 := physical c5208 f5208 t5208 check5208
theorem check5236 : FifthStrict.CornerKernel.rawCheck f5236 t5236 c5236.box = true := check_of_batch batchCheckOK 4 rfl
theorem area5236 : StrictCut c5236 := physical c5236 f5236 t5236 check5236
theorem check5237 : FifthStrict.CornerKernel.rawCheck f5237 t5237 c5237.box = true := check_of_batch batchCheckOK 5 rfl
theorem area5237 : StrictCut c5237 := physical c5237 f5237 t5237 check5237
theorem check5242 : FifthStrict.CornerKernel.rawCheck f5242 t5242 c5242.box = true := check_of_batch batchCheckOK 6 rfl
theorem area5242 : StrictCut c5242 := physical c5242 f5242 t5242 check5242
theorem check5243 : FifthStrict.CornerKernel.rawCheck f5243 t5243 c5243.box = true := check_of_batch batchCheckOK 7 rfl
theorem area5243 : StrictCut c5243 := physical c5243 f5243 t5243 check5243
theorem check5259 : FifthStrict.CornerKernel.rawCheck f5259 t5259 c5259.box = true := check_of_batch batchCheckOK 8 rfl
theorem area5259 : StrictCut c5259 := physical c5259 f5259 t5259 check5259
theorem check5260 : FifthStrict.CornerKernel.rawCheck f5260 t5260 c5260.box = true := check_of_batch batchCheckOK 9 rfl
theorem area5260 : StrictCut c5260 := physical c5260 f5260 t5260 check5260
theorem check5264 : FifthStrict.CornerKernel.rawCheck f5264 t5264 c5264.box = true := check_of_batch batchCheckOK 10 rfl
theorem area5264 : StrictCut c5264 := physical c5264 f5264 t5264 check5264
theorem check5269 : FifthStrict.CornerKernel.rawCheck f5269 t5269 c5269.box = true := check_of_batch batchCheckOK 11 rfl
theorem area5269 : StrictCut c5269 := physical c5269 f5269 t5269 check5269
theorem check5270 : FifthStrict.CornerKernel.rawCheck f5270 t5270 c5270.box = true := check_of_batch batchCheckOK 12 rfl
theorem area5270 : StrictCut c5270 := physical c5270 f5270 t5270 check5270
theorem check5272 : FifthStrict.CornerKernel.rawCheck f5272 t5272 c5272.box = true := check_of_batch batchCheckOK 13 rfl
theorem area5272 : StrictCut c5272 := physical c5272 f5272 t5272 check5272
theorem check5301 : FifthStrict.CornerKernel.rawCheck f5301 t5301 c5301.box = true := check_of_batch batchCheckOK 14 rfl
theorem area5301 : StrictCut c5301 := physical c5301 f5301 t5301 check5301
theorem check5322 : FifthStrict.CornerKernel.rawCheck f5322 t5322 c5322.box = true := check_of_batch batchCheckOK 15 rfl
theorem area5322 : StrictCut c5322 := physical c5322 f5322 t5322 check5322
theorem check5324 : FifthStrict.CornerKernel.rawCheck f5324 t5324 c5324.box = true := check_of_batch batchCheckOK 16 rfl
theorem area5324 : StrictCut c5324 := physical c5324 f5324 t5324 check5324
theorem check5326 : FifthStrict.CornerKernel.rawCheck f5326 t5326 c5326.box = true := check_of_batch batchCheckOK 17 rfl
theorem area5326 : StrictCut c5326 := physical c5326 f5326 t5326 check5326
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area5150
  · exact area5156
  · exact area5205
  · exact area5208
  · exact area5236
  · exact area5237
  · exact area5242
  · exact area5243
  · exact area5259
  · exact area5260
  · exact area5264
  · exact area5269
  · exact area5270
  · exact area5272
  · exact area5301
  · exact area5322
  · exact area5324
  · exact area5326
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0606
