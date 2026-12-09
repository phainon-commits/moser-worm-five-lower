import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0205
def c3972 : Cut := ⟨3972,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3972 : AnnotatedLeaf := [⟨⟨9614001802569124,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨17364289275579463,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨45079302959779348,[0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.rotate 4 .terminal)⟩]
def t3972 : CornerProof.Search := .done
def c3975 : Cut := ⟨3975,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3975 : AnnotatedLeaf := [⟨⟨1328071826377244,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨27492756358845539,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨43236765852705152,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3975 : CornerProof.Search := .done
def c3976 : Cut := ⟨3976,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3976 : AnnotatedLeaf := [⟨⟨1328071826377244,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨27492756358845539,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨43236765852705152,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3976 : CornerProof.Search := .done
def c3978 : Cut := ⟨3978,[(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-8610882487532389,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f3978 : AnnotatedLeaf := [⟨⟨1328071826377244,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨27492756358845539,[0, 9, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨43236765852705152,[0, 9, 6, 2, 7, 10, 11, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t3978 : CornerProof.Search := .done
def c3980 : Cut := ⟨3980,[(74279496396298625,75458536021636699),(350174768725407793,351943328163414903),(0,3537118876014220),(16318180760227669,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]⟩
def f3980 : AnnotatedLeaf := [⟨⟨9447832234916455,[0, 6, 2, 7, 10, 11, 1, 3, 8, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨17120600076203197,[0, 9, 6, 2, 7, 10, 1, 3, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨45489161726808282,[0, 9, 6, 2, 7, 10, 11, 1, 3, 8, 5, 12]⟩,(.cut 0 6 true (.side 9 true) (.cut 1 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t3980 : CornerProof.Search := .done
def c4008 : Cut := ⟨4008,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]⟩
def f4008 : AnnotatedLeaf := [⟨⟨16915150544946168,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨34316168440897891,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20826275052083875,[0, 9, 5, 1, 6, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩]
def t4008 : CornerProof.Search := .done
def c4009 : Cut := ⟨4009,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4009 : AnnotatedLeaf := [⟨⟨16915150544946168,[0, 9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 3 7 true (.side 1 true) .terminal (.cut 1 4 true (.side 0 true) .terminal .terminal))⟩,⟨⟨34316168440897891,[0, 9, 2, 5, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩,⟨⟨20826275052083875,[0, 9, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩]
def t4009 : CornerProof.Search := .done
def c4019 : Cut := ⟨4019,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4019 : AnnotatedLeaf := [⟨⟨21259378229855158,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25723668782353301,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25074547025719476,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t4019 : CornerProof.Search := .done
def c4020 : Cut := ⟨4020,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(5439393586742556,8159090380113834),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4020 : AnnotatedLeaf := [⟨⟨21259378229855158,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨25723668782353301,[0, 9, 2, 5, 3, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 3 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨25074547025719476,[0, 8, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩]
def t4020 : CornerProof.Search := .done
def c4023 : Cut := ⟨4023,[(0,4716158501352293),(113187804032455044,120262041784483484),(3537118876014220,7074237752028440),(8159090380113834,10878787173485113),(8610882487532388,10763603109415485),(8159090380113834,10878787173485113),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]⟩
def f4023 : AnnotatedLeaf := [⟨⟨387615092152583,[0, 5, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨41030012411587150,[0, 9, 5, 1, 6, 4, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩,⟨⟨30639966534188201,[0, 2, 5, 1, 6, 4, 7, 12]⟩,(.rotate 4 .terminal)⟩]
def t4023 : CornerProof.Search := .done
def c4028 : Cut := ⟨4028,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(0,3537118876014220),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4028 : AnnotatedLeaf := [⟨⟨25593150141696462,[0, 6, 2, 7, 10, 11, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩,⟨⟨10948822327031178,[0, 6, 2, 7, 11, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨35515621569200295,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t4028 : CornerProof.Search := .done
def c4036 : Cut := ⟨4036,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(3537118876014220,7074237752028440),(16318180760227669,17678029156913308),(-8072702332061615,-7534522176590841),(10878787173485113,12238635570170752),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]⟩
def f4036 : AnnotatedLeaf := [⟨⟨13261140863990685,[0, 6, 2, 7, 1, 3, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨5332855353093569,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨53463597820843681,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t4036 : CornerProof.Search := .done
def c4059 : Cut := ⟨4059,[(70742377520284405,71921417145622478),(343100530973379353,344869090411386463),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-8072702332061615,-7534522176590841),(13598483966856391,14958332363542030),(-10763603109415486,-8610882487532389),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]⟩
def f4059 : AnnotatedLeaf := [⟨⟨4541085356883312,[0, 9, 2, 7, 1, 3, 8, 5, 12]⟩,(.cut 2 6 true (.side 7 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨5480952299700773,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨62035556381343849,[0, 9, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 0 3 true (.side 6 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩]
def t4059 : CornerProof.Search := .done
def c4080 : Cut := ⟨4080,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(3537118876014220,7074237752028440),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4080 : AnnotatedLeaf := [⟨⟨47842695214159749,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1566462773412626,[4, 0, 9, 6, 2, 1, 11, 8, 5]⟩,(.cut 2 7 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨22648436050355560,[4, 9, 6, 2, 7, 10, 1, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4080 : CornerProof.Search := .done
def c4095 : Cut := ⟨4095,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(-8610882487532389,-7534522176590841),(-14958332363542032,-13598483966856393),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f4095 : AnnotatedLeaf := [⟨⟨39492661697232919,[4, 0, 9, 6, 2, 7, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨22787263170426191,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9777669170268825,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4095 : CornerProof.Search := .done
def c4106 : Cut := ⟨4106,[(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-8610882487532389,-7534522176590841),(-16318180760227671,-14958332363542032),(-9687242798473938,-9149062643003164),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f4106 : AnnotatedLeaf := [⟨⟨16781470737638885,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.rotate 2 .terminal)⟩,⟨⟨2607578779927964,[4, 0, 9, 6, 2, 7, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩,⟨⟨52668544520361086,[4, 0, 9, 6, 2, 7, 10, 1, 11, 8, 5]⟩,(.cut 0 5 true (.side 0 true) (.cut 0 3 true (.side 0 true) .terminal .terminal) (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩]
def t4106 : CornerProof.Search := .done
def c4110 : Cut := ⟨4110,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8610882487532389,-6458161865649292),(-11558711371827934,-10878787173485114),(-8610882487532389,-8341792409797002),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4110 : AnnotatedLeaf := [⟨⟨15093340141185295,[9, 6, 2, 7, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨873788903231792,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨56090464993510847,[9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4110 : CornerProof.Search := .done
def c4114 : Cut := ⟨4114,[(68384298269608258,70742377520284405),(343100530973379353,346637649849393573),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-8323320085277409,-6458161865649292),(-11558711371827934,-10878787173485114),(-8341792409797002,-8072702332061615),(-5439393586742557,-4079545190056918),(-1076360310941549,0)]⟩
def f4114 : AnnotatedLeaf := [⟨⟨15093340141185295,[9, 6, 2, 7, 1, 3, 4, 12]⟩,.terminal⟩,⟨⟨873788903231792,[9, 6, 2, 1, 11, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨56090464993510847,[9, 6, 2, 7, 1, 8, 5, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t4114 : CornerProof.Search := .done
def cuts : List Cut := [c3972,c3975,c3976,c3978,c3980,c4008,c4009,c4019,c4020,c4023,c4028,c4036,c4059,c4080,c4095,c4106,c4110,c4114]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f3972,t3972,c3972.box),(f3975,t3975,c3975.box),(f3976,t3976,c3976.box),(f3978,t3978,c3978.box),(f3980,t3980,c3980.box),(f4008,t4008,c4008.box),(f4009,t4009,c4009.box),(f4019,t4019,c4019.box),(f4020,t4020,c4020.box),(f4023,t4023,c4023.box),(f4028,t4028,c4028.box),(f4036,t4036,c4036.box),(f4059,t4059,c4059.box),(f4080,t4080,c4080.box),(f4095,t4095,c4095.box),(f4106,t4106,c4106.box),(f4110,t4110,c4110.box),(f4114,t4114,c4114.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check3972 : FifthStrict.CornerKernel.rawCheck f3972 t3972 c3972.box = true := check_of_batch batchCheckOK 0 rfl
theorem area3972 : StrictCut c3972 := physical c3972 f3972 t3972 check3972
theorem check3975 : FifthStrict.CornerKernel.rawCheck f3975 t3975 c3975.box = true := check_of_batch batchCheckOK 1 rfl
theorem area3975 : StrictCut c3975 := physical c3975 f3975 t3975 check3975
theorem check3976 : FifthStrict.CornerKernel.rawCheck f3976 t3976 c3976.box = true := check_of_batch batchCheckOK 2 rfl
theorem area3976 : StrictCut c3976 := physical c3976 f3976 t3976 check3976
theorem check3978 : FifthStrict.CornerKernel.rawCheck f3978 t3978 c3978.box = true := check_of_batch batchCheckOK 3 rfl
theorem area3978 : StrictCut c3978 := physical c3978 f3978 t3978 check3978
theorem check3980 : FifthStrict.CornerKernel.rawCheck f3980 t3980 c3980.box = true := check_of_batch batchCheckOK 4 rfl
theorem area3980 : StrictCut c3980 := physical c3980 f3980 t3980 check3980
theorem check4008 : FifthStrict.CornerKernel.rawCheck f4008 t4008 c4008.box = true := check_of_batch batchCheckOK 5 rfl
theorem area4008 : StrictCut c4008 := physical c4008 f4008 t4008 check4008
theorem check4009 : FifthStrict.CornerKernel.rawCheck f4009 t4009 c4009.box = true := check_of_batch batchCheckOK 6 rfl
theorem area4009 : StrictCut c4009 := physical c4009 f4009 t4009 check4009
theorem check4019 : FifthStrict.CornerKernel.rawCheck f4019 t4019 c4019.box = true := check_of_batch batchCheckOK 7 rfl
theorem area4019 : StrictCut c4019 := physical c4019 f4019 t4019 check4019
theorem check4020 : FifthStrict.CornerKernel.rawCheck f4020 t4020 c4020.box = true := check_of_batch batchCheckOK 8 rfl
theorem area4020 : StrictCut c4020 := physical c4020 f4020 t4020 check4020
theorem check4023 : FifthStrict.CornerKernel.rawCheck f4023 t4023 c4023.box = true := check_of_batch batchCheckOK 9 rfl
theorem area4023 : StrictCut c4023 := physical c4023 f4023 t4023 check4023
theorem check4028 : FifthStrict.CornerKernel.rawCheck f4028 t4028 c4028.box = true := check_of_batch batchCheckOK 10 rfl
theorem area4028 : StrictCut c4028 := physical c4028 f4028 t4028 check4028
theorem check4036 : FifthStrict.CornerKernel.rawCheck f4036 t4036 c4036.box = true := check_of_batch batchCheckOK 11 rfl
theorem area4036 : StrictCut c4036 := physical c4036 f4036 t4036 check4036
theorem check4059 : FifthStrict.CornerKernel.rawCheck f4059 t4059 c4059.box = true := check_of_batch batchCheckOK 12 rfl
theorem area4059 : StrictCut c4059 := physical c4059 f4059 t4059 check4059
theorem check4080 : FifthStrict.CornerKernel.rawCheck f4080 t4080 c4080.box = true := check_of_batch batchCheckOK 13 rfl
theorem area4080 : StrictCut c4080 := physical c4080 f4080 t4080 check4080
theorem check4095 : FifthStrict.CornerKernel.rawCheck f4095 t4095 c4095.box = true := check_of_batch batchCheckOK 14 rfl
theorem area4095 : StrictCut c4095 := physical c4095 f4095 t4095 check4095
theorem check4106 : FifthStrict.CornerKernel.rawCheck f4106 t4106 c4106.box = true := check_of_batch batchCheckOK 15 rfl
theorem area4106 : StrictCut c4106 := physical c4106 f4106 t4106 check4106
theorem check4110 : FifthStrict.CornerKernel.rawCheck f4110 t4110 c4110.box = true := check_of_batch batchCheckOK 16 rfl
theorem area4110 : StrictCut c4110 := physical c4110 f4110 t4110 check4110
theorem check4114 : FifthStrict.CornerKernel.rawCheck f4114 t4114 c4114.box = true := check_of_batch batchCheckOK 17 rfl
theorem area4114 : StrictCut c4114 := physical c4114 f4114 t4114 check4114
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area3972
  · exact area3975
  · exact area3976
  · exact area3978
  · exact area3980
  · exact area4008
  · exact area4009
  · exact area4019
  · exact area4020
  · exact area4023
  · exact area4028
  · exact area4036
  · exact area4059
  · exact area4080
  · exact area4095
  · exact area4106
  · exact area4110
  · exact area4114
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0205
