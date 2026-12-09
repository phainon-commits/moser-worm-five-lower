import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0411
def c3697 : Cut := ⟨3697,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-8610882487532389,-7534522176590841),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3697 : AnnotatedLeaf := [⟨⟨14536277740635786,[9, 6, 2, 1, 8, 5, 12]⟩,.terminal⟩,⟨⟨1793742226407502,[12, 0, 6, 2, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨43658951584403748,[9, 6, 2, 7, 1, 8, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨12068622486480898,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3697 : CornerProof.Search := .done
def c3701 : Cut := ⟨3701,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-8610882487532389,-7534522176590841),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f3701 : AnnotatedLeaf := [⟨⟨13464936241118979,[0, 9, 6, 2, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨1672933634777650,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨29794373982802,[0, 9, 6, 2, 1, 8, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨56889929788048503,[2, 7, 10, 1, 11, 8, 5, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩]
def t3701 : CornerProof.Search := .done
def c3710 : Cut := ⟨3710,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3710 : AnnotatedLeaf := [⟨⟨11021855292662003,[9, 6, 2, 1, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28173483296800339,[9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3942430505328237,[9, 6, 2, 7, 1, 3, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨28919824943137354,[9, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t3710 : CornerProof.Search := .done
def c3716 : Cut := ⟨3716,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3716 : AnnotatedLeaf := [⟨⟨12561519848418387,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 10 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨9795253817287465,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46448244844688589,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨3252575527533494,[0, 9, 6, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3716 : CornerProof.Search := .done
def c3728 : Cut := ⟨3728,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3728 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3728 : CornerProof.Search := .done
def c3731 : Cut := ⟨3731,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3731 : AnnotatedLeaf := [⟨⟨13461180874086918,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨10235459701867606,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨6874197907168116,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 4 .terminal)⟩,⟨⟨41486755554805294,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩]
def t3731 : CornerProof.Search := .done
def c3736 : Cut := ⟨3736,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3736 : AnnotatedLeaf := [⟨⟨13461180874086918,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10235459701867606,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨6874197907168116,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨41486755554805294,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3736 : CornerProof.Search := .done
def c3741 : Cut := ⟨3741,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f3741 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3741 : CornerProof.Search := .done
def c3742 : Cut := ⟨3742,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3742 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3742 : CornerProof.Search := .done
def c3746 : Cut := ⟨3746,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3746 : AnnotatedLeaf := [⟨⟨13461180874086918,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10235459701867606,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨6874197907168116,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨41486755554805294,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3746 : CornerProof.Search := .done
def c3747 : Cut := ⟨3747,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3747 : AnnotatedLeaf := [⟨⟨8774018718706436,[0, 9, 6, 2, 10, 1, 11, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨12504298048301740,[0, 6, 2, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨40595796520448734,[0, 6, 2, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨10183480750471024,[0, 9, 6, 2, 10, 1, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3747 : CornerProof.Search := .done
def c3749 : Cut := ⟨3749,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-8610882487532389,-6458161865649292),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f3749 : AnnotatedLeaf := [⟨⟨13461180874086918,[0, 9, 6, 2, 10, 1, 4]⟩,(.rotate 6 .terminal)⟩,⟨⟨10235459701867606,[0, 6, 2, 10, 1, 8, 5]⟩,.terminal⟩,⟨⟨6874197907168116,[0, 9, 6, 2, 10, 1, 5]⟩,(.rotate 6 .terminal)⟩,⟨⟨41486755554805294,[0, 9, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t3749 : CornerProof.Search := .done
def c3752 : Cut := ⟨3752,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f3752 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3752 : CornerProof.Search := .done
def c3753 : Cut := ⟨3753,[(66026219018932111,70742377520284405),(339563412097365133,343100530973379353),(10611356628042660,14148475504056880),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-12238635570170754,-10878787173485114),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f3753 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3753 : CornerProof.Search := .done
def c3754 : Cut := ⟨3754,[(66026219018932111,70742377520284405),(342216251254375798,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-6458161865649292,-5381801554707744),(-11558711371827934,-10878787173485114),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]⟩
def f3754 : AnnotatedLeaf := [⟨⟨23380330820254753,[0, 9, 6, 2, 1, 8, 5]⟩,.terminal⟩,⟨⟨9729397283619659,[0, 9, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨22908352354327227,[0, 9, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨16039513579726295,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3754 : CornerProof.Search := .done
def c3758 : Cut := ⟨3758,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-2152720621883098,0)]⟩
def f3758 : AnnotatedLeaf := [⟨⟨7547352751785233,[0, 6, 2, 7, 1, 12]⟩,.terminal⟩,⟨⟨33289629687222889,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10906450588239432,[0, 6, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨20314161010680381,[0, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩]
def t3758 : CornerProof.Search := .done
def c3760 : Cut := ⟨3760,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f3760 : AnnotatedLeaf := [⟨⟨1569978032646635,[9, 6, 2, 7, 1, 11, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨26679872118487882,[9, 6, 2, 7, 1, 4, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨39496939036015010,[9, 6, 2, 1, 5, 12, 0]⟩,(.rotate 1 .terminal)⟩,⟨⟨4310804850778407,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 1 .terminal)⟩]
def t3760 : CornerProof.Search := .done
def c3766 : Cut := ⟨3766,[(66026219018932111,70742377520284405),(343984810692382908,344869090411386463),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-8610882487532389,-8072702332061615),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-1359848396685640,0),(-2152720621883098,0)]⟩
def f3766 : AnnotatedLeaf := [⟨⟨18643207374471705,[0, 6, 2, 7, 10, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13387072750556634,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨20739296203818137,[0, 6, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨19288017709081458,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t3766 : CornerProof.Search := .done
def cuts : List Cut := [c3697,c3701,c3710,c3716,c3728,c3731,c3736,c3741,c3742,c3746,c3747,c3749,c3752,c3753,c3754,c3758,c3760,c3766]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3697,t3697,c3697.box),(f3701,t3701,c3701.box),(f3710,t3710,c3710.box),(f3716,t3716,c3716.box),(f3728,t3728,c3728.box),(f3731,t3731,c3731.box),(f3736,t3736,c3736.box),(f3741,t3741,c3741.box),(f3742,t3742,c3742.box),(f3746,t3746,c3746.box),(f3747,t3747,c3747.box),(f3749,t3749,c3749.box),(f3752,t3752,c3752.box),(f3753,t3753,c3753.box),(f3754,t3754,c3754.box),(f3758,t3758,c3758.box),(f3760,t3760,c3760.box),(f3766,t3766,c3766.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3697 : FifthStrict.CornerKernel.rawCheck f3697 t3697 c3697.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3697 : StrictCut c3697 := physical c3697 f3697 t3697 check3697
theorem check3701 : FifthStrict.CornerKernel.rawCheck f3701 t3701 c3701.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3701 : StrictCut c3701 := physical c3701 f3701 t3701 check3701
theorem check3710 : FifthStrict.CornerKernel.rawCheck f3710 t3710 c3710.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3710 : StrictCut c3710 := physical c3710 f3710 t3710 check3710
theorem check3716 : FifthStrict.CornerKernel.rawCheck f3716 t3716 c3716.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3716 : StrictCut c3716 := physical c3716 f3716 t3716 check3716
theorem check3728 : FifthStrict.CornerKernel.rawCheck f3728 t3728 c3728.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3728 : StrictCut c3728 := physical c3728 f3728 t3728 check3728
theorem check3731 : FifthStrict.CornerKernel.rawCheck f3731 t3731 c3731.box = true := check_of_batch batchCheckOK 5 rfl
theorem area3731 : StrictCut c3731 := physical c3731 f3731 t3731 check3731
theorem check3736 : FifthStrict.CornerKernel.rawCheck f3736 t3736 c3736.box = true := check_of_batch batchCheckOK 6 rfl
theorem area3736 : StrictCut c3736 := physical c3736 f3736 t3736 check3736
theorem check3741 : FifthStrict.CornerKernel.rawCheck f3741 t3741 c3741.box = true := check_of_batch batchCheckOK 7 rfl
theorem area3741 : StrictCut c3741 := physical c3741 f3741 t3741 check3741
theorem check3742 : FifthStrict.CornerKernel.rawCheck f3742 t3742 c3742.box = true := check_of_batch batchCheckOK 8 rfl
theorem area3742 : StrictCut c3742 := physical c3742 f3742 t3742 check3742
theorem check3746 : FifthStrict.CornerKernel.rawCheck f3746 t3746 c3746.box = true := check_of_batch batchCheckOK 9 rfl
theorem area3746 : StrictCut c3746 := physical c3746 f3746 t3746 check3746
theorem check3747 : FifthStrict.CornerKernel.rawCheck f3747 t3747 c3747.box = true := check_of_batch batchCheckOK 10 rfl
theorem area3747 : StrictCut c3747 := physical c3747 f3747 t3747 check3747
theorem check3749 : FifthStrict.CornerKernel.rawCheck f3749 t3749 c3749.box = true := check_of_batch batchCheckOK 11 rfl
theorem area3749 : StrictCut c3749 := physical c3749 f3749 t3749 check3749
theorem check3752 : FifthStrict.CornerKernel.rawCheck f3752 t3752 c3752.box = true := check_of_batch batchCheckOK 12 rfl
theorem area3752 : StrictCut c3752 := physical c3752 f3752 t3752 check3752
theorem check3753 : FifthStrict.CornerKernel.rawCheck f3753 t3753 c3753.box = true := check_of_batch batchCheckOK 13 rfl
theorem area3753 : StrictCut c3753 := physical c3753 f3753 t3753 check3753
theorem check3754 : FifthStrict.CornerKernel.rawCheck f3754 t3754 c3754.box = true := check_of_batch batchCheckOK 14 rfl
theorem area3754 : StrictCut c3754 := physical c3754 f3754 t3754 check3754
theorem check3758 : FifthStrict.CornerKernel.rawCheck f3758 t3758 c3758.box = true := check_of_batch batchCheckOK 15 rfl
theorem area3758 : StrictCut c3758 := physical c3758 f3758 t3758 check3758
theorem check3760 : FifthStrict.CornerKernel.rawCheck f3760 t3760 c3760.box = true := check_of_batch batchCheckOK 16 rfl
theorem area3760 : StrictCut c3760 := physical c3760 f3760 t3760 check3760
theorem check3766 : FifthStrict.CornerKernel.rawCheck f3766 t3766 c3766.box = true := check_of_batch batchCheckOK 17 rfl
theorem area3766 : StrictCut c3766 := physical c3766 f3766 t3766 check3766
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3697
  · exact area3701
  · exact area3710
  · exact area3716
  · exact area3728
  · exact area3731
  · exact area3736
  · exact area3741
  · exact area3742
  · exact area3746
  · exact area3747
  · exact area3749
  · exact area3752
  · exact area3753
  · exact area3754
  · exact area3758
  · exact area3760
  · exact area3766
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0411
