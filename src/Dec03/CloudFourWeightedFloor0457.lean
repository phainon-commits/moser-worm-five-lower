import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0457
def c9679 : Cut := ⟨9679,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9252436467409974),(-2719696793371279,-1359848396685640),(-2152720621883098,-453263163200837)]⟩
def f9679 : AnnotatedLeaf := [⟨⟨9034984735059611,[0, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1828119319255929,[0, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25200785085002492,[0, 9, 6, 2, 7, 10, 1, 11, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨35993704898609903,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9679 : CornerProof.Search := .done
def c9682 : Cut := ⟨9682,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-13598483966856393,-12238635570170754),(-10763603109415486,-9196312969141653),(-1359848396685640,0),(-2152720621883098,-429376070777264)]⟩
def f9682 : AnnotatedLeaf := [⟨⟨8519148486578493,[6, 2, 10, 1, 11, 12, 0]⟩,.terminal⟩,⟨⟨26523134313434026,[6, 2, 10, 1, 11, 5, 0]⟩,.terminal⟩,⟨⟨20961605842985755,[6, 2, 10, 1, 4, 0]⟩,.terminal⟩,⟨⟨16053705394929659,[0, 6, 2, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩]
def t9682 : CornerProof.Search := .done
def c9686 : Cut := ⟨9686,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f9686 : AnnotatedLeaf := [⟨⟨10192526068193011,[0, 9, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨6587267745117422,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨53686892991724956,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1590907232892545,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9686 : CornerProof.Search := .done
def c9689 : Cut := ⟨9689,[(70742377520284405,73100456770960552),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(-9149062643003164,-8610882487532389),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f9689 : AnnotatedLeaf := [⟨⟨136587835629871,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩,⟨⟨21281484923245242,[0, 6, 2, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨40670594536845519,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9968926742207302,[6, 2, 7, 10, 1, 4, 0]⟩,.terminal⟩]
def t9689 : CornerProof.Search := .done
def c9690 : Cut := ⟨9690,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12257834055094263,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9690 : AnnotatedLeaf := [⟨⟨2197290117293000,[4, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨27230301200253976,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨34160732788625895,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8469269931755063,[4, 9, 6, 2, 7, 1, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩]
def t9690 : CornerProof.Search := .done
def c9697 : Cut := ⟨9697,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332236649927277),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9697 : AnnotatedLeaf := [⟨⟨29495030697820450,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨4760391424119039,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7724276778957151,[2, 1, 11, 8, 5, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30077895137031295,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t9697 : CornerProof.Search := .done
def c9707 : Cut := ⟨9707,[(70742377520284405,73100456770960552),(344869090411386463,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-9332238811655098),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]⟩
def f9707 : AnnotatedLeaf := [⟨⟨29495030697820450,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨4760391424119039,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7724276778957151,[2, 1, 11, 8, 5, 0, 9, 6]⟩,.terminal⟩,⟨⟨30077895137031295,[2, 7, 10, 1, 11, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 10 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩]
def t9707 : CornerProof.Search := .done
def c9712 : Cut := ⟨9712,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9712 : AnnotatedLeaf := [⟨⟨19106811595050520,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12768475383390809,[4, 0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 7 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨27218520864492685,[6, 2, 7, 1, 11, 8, 4, 9]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨12963786194993920,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t9712 : CornerProof.Search := .done
def c9718 : Cut := ⟨9718,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-17678029156913310,-16998104958570491),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9718 : AnnotatedLeaf := [⟨⟨19106811595050520,[2, 10, 1, 5, 4, 0, 9, 6]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨12768475383390809,[4, 0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27218520864492685,[6, 2, 7, 1, 11, 8, 4, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨12963786194993920,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩]
def t9718 : CornerProof.Search := .done
def c9731 : Cut := ⟨9731,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9731 : AnnotatedLeaf := [⟨⟨10450341150074096,[4, 6, 2, 7, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨14031421916564544,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨36962609034212015,[4, 9, 6, 2, 7, 10, 1, 11, 3, 5]⟩,(.cut 3 8 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨10613221937077279,[4, 9, 6, 2, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t9731 : CornerProof.Search := .done
def c9733 : Cut := ⟨9733,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8787160582707073),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9733 : AnnotatedLeaf := [⟨⟨6716875361612840,[4, 6, 2, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨11253480609644439,[4, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨23904914932709669,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨30182323133960986,[2, 7, 10, 1, 11, 5, 4, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t9733 : CornerProof.Search := .done
def c9734 : Cut := ⟨9734,[(73100456770960552,75458536021636699),(344869090411386463,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9687242798473938,-9149062643003164),(-18357953355256130,-17678029156913310),(-10763603109415486,-8787160582707073),(-5439393586742557,-2719696793371279),(-2152720621883098,-231259480577504)]⟩
def f9734 : AnnotatedLeaf := [⟨⟨5669170266149948,[6, 2, 1, 11, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨45561184300855507,[4, 6, 2, 1, 11, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨11975894811305220,[4, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8851344659617259,[4, 9, 6, 2, 1, 12]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩]
def t9734 : CornerProof.Search := .done
def c9759 : Cut := ⟨9759,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9759 : AnnotatedLeaf := [⟨⟨21339382140530188,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨18930846176707211,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6684208706558301,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25103157014132234,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9759 : CornerProof.Search := .done
def c9760 : Cut := ⟨9760,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f9760 : AnnotatedLeaf := [⟨⟨197161827275919,[0, 6, 2, 7, 1, 11, 12]⟩,.terminal⟩,⟨⟨4928142367898214,[0, 6, 2, 7, 10, 1, 8, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨22124713503268111,[6, 2, 7, 10, 1, 11, 5, 0]⟩,(.rotate 6 .terminal)⟩,⟨⟨44807576339485690,[0, 6, 2, 7, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9760 : CornerProof.Search := .done
def c9761 : Cut := ⟨9761,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9761 : AnnotatedLeaf := [⟨⟨21339382140530188,[0, 6, 2, 10, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨18930846176707211,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6684208706558301,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25103157014132234,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9761 : CornerProof.Search := .done
def c9765 : Cut := ⟨9765,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f9765 : AnnotatedLeaf := [⟨⟨21339382140530188,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨18930846176707211,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.rotate 7 .terminal)⟩,⟨⟨6684208706558301,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25103157014132234,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9765 : CornerProof.Search := .done
def c9766 : Cut := ⟨9766,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9766 : AnnotatedLeaf := [⟨⟨21339382140530188,[0, 6, 2, 10, 1, 11, 5]⟩,.terminal⟩,⟨⟨18930846176707211,[0, 9, 6, 2, 7, 10, 1, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨6684208706558301,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25103157014132234,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t9766 : CornerProof.Search := .done
def c9768 : Cut := ⟨9768,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-16318180760227671,-13598483966856393),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f9768 : AnnotatedLeaf := [⟨⟨3730795117853427,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨9594981984450030,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨8025560884947714,[0, 6, 2, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨50706256050676762,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t9768 : CornerProof.Search := .done
def cuts : List Cut := [c9679,c9682,c9686,c9689,c9690,c9697,c9707,c9712,c9718,c9731,c9733,c9734,c9759,c9760,c9761,c9765,c9766,c9768]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f9679,t9679,c9679.box),(f9682,t9682,c9682.box),(f9686,t9686,c9686.box),(f9689,t9689,c9689.box),(f9690,t9690,c9690.box),(f9697,t9697,c9697.box),(f9707,t9707,c9707.box),(f9712,t9712,c9712.box),(f9718,t9718,c9718.box),(f9731,t9731,c9731.box),(f9733,t9733,c9733.box),(f9734,t9734,c9734.box),(f9759,t9759,c9759.box),(f9760,t9760,c9760.box),(f9761,t9761,c9761.box),(f9765,t9765,c9765.box),(f9766,t9766,c9766.box),(f9768,t9768,c9768.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check9679 : FifthStrict.CornerKernel.rawCheck f9679 t9679 c9679.box = true := check_of_batch batchCheckOK 0 rfl
theorem area9679 : StrictCut c9679 := physical c9679 f9679 t9679 check9679
theorem check9682 : FifthStrict.CornerKernel.rawCheck f9682 t9682 c9682.box = true := check_of_batch batchCheckOK 1 rfl
theorem area9682 : StrictCut c9682 := physical c9682 f9682 t9682 check9682
theorem check9686 : FifthStrict.CornerKernel.rawCheck f9686 t9686 c9686.box = true := check_of_batch batchCheckOK 2 rfl
theorem area9686 : StrictCut c9686 := physical c9686 f9686 t9686 check9686
theorem check9689 : FifthStrict.CornerKernel.rawCheck f9689 t9689 c9689.box = true := check_of_batch batchCheckOK 3 rfl
theorem area9689 : StrictCut c9689 := physical c9689 f9689 t9689 check9689
theorem check9690 : FifthStrict.CornerKernel.rawCheck f9690 t9690 c9690.box = true := check_of_batch batchCheckOK 4 rfl
theorem area9690 : StrictCut c9690 := physical c9690 f9690 t9690 check9690
theorem check9697 : FifthStrict.CornerKernel.rawCheck f9697 t9697 c9697.box = true := check_of_batch batchCheckOK 5 rfl
theorem area9697 : StrictCut c9697 := physical c9697 f9697 t9697 check9697
theorem check9707 : FifthStrict.CornerKernel.rawCheck f9707 t9707 c9707.box = true := check_of_batch batchCheckOK 6 rfl
theorem area9707 : StrictCut c9707 := physical c9707 f9707 t9707 check9707
theorem check9712 : FifthStrict.CornerKernel.rawCheck f9712 t9712 c9712.box = true := check_of_batch batchCheckOK 7 rfl
theorem area9712 : StrictCut c9712 := physical c9712 f9712 t9712 check9712
theorem check9718 : FifthStrict.CornerKernel.rawCheck f9718 t9718 c9718.box = true := check_of_batch batchCheckOK 8 rfl
theorem area9718 : StrictCut c9718 := physical c9718 f9718 t9718 check9718
theorem check9731 : FifthStrict.CornerKernel.rawCheck f9731 t9731 c9731.box = true := check_of_batch batchCheckOK 9 rfl
theorem area9731 : StrictCut c9731 := physical c9731 f9731 t9731 check9731
theorem check9733 : FifthStrict.CornerKernel.rawCheck f9733 t9733 c9733.box = true := check_of_batch batchCheckOK 10 rfl
theorem area9733 : StrictCut c9733 := physical c9733 f9733 t9733 check9733
theorem check9734 : FifthStrict.CornerKernel.rawCheck f9734 t9734 c9734.box = true := check_of_batch batchCheckOK 11 rfl
theorem area9734 : StrictCut c9734 := physical c9734 f9734 t9734 check9734
theorem check9759 : FifthStrict.CornerKernel.rawCheck f9759 t9759 c9759.box = true := check_of_batch batchCheckOK 12 rfl
theorem area9759 : StrictCut c9759 := physical c9759 f9759 t9759 check9759
theorem check9760 : FifthStrict.CornerKernel.rawCheck f9760 t9760 c9760.box = true := check_of_batch batchCheckOK 13 rfl
theorem area9760 : StrictCut c9760 := physical c9760 f9760 t9760 check9760
theorem check9761 : FifthStrict.CornerKernel.rawCheck f9761 t9761 c9761.box = true := check_of_batch batchCheckOK 14 rfl
theorem area9761 : StrictCut c9761 := physical c9761 f9761 t9761 check9761
theorem check9765 : FifthStrict.CornerKernel.rawCheck f9765 t9765 c9765.box = true := check_of_batch batchCheckOK 15 rfl
theorem area9765 : StrictCut c9765 := physical c9765 f9765 t9765 check9765
theorem check9766 : FifthStrict.CornerKernel.rawCheck f9766 t9766 c9766.box = true := check_of_batch batchCheckOK 16 rfl
theorem area9766 : StrictCut c9766 := physical c9766 f9766 t9766 check9766
theorem check9768 : FifthStrict.CornerKernel.rawCheck f9768 t9768 c9768.box = true := check_of_batch batchCheckOK 17 rfl
theorem area9768 : StrictCut c9768 := physical c9768 f9768 t9768 check9768
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area9679
  · exact area9682
  · exact area9686
  · exact area9689
  · exact area9690
  · exact area9697
  · exact area9707
  · exact area9712
  · exact area9718
  · exact area9731
  · exact area9733
  · exact area9734
  · exact area9759
  · exact area9760
  · exact area9761
  · exact area9765
  · exact area9766
  · exact area9768
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0457
