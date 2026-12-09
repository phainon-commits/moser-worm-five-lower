import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0383
def c33718 : Cut := ⟨33718,[(62489100142917890,63668139768255964),(343100530973379353,346637649849393573),(7074237752028440,7516377611530217),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-10763603109415486,-8610882487532389),(-339962099171410,0),(-4305441243766195,-2152720621883098)]⟩
def f33718 : AnnotatedLeaf := [⟨⟨9726993442282553,[0, 9, 2, 7, 10, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨48013461311521198,[0, 9, 6, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨14317139284124183,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩]
def t33718 : CornerProof.Search := .done
def c33721 : Cut := ⟨33721,[(66026219018932111,67205258644270184),(339563412097365133,341331971535372243),(3537118876014220,7074237752028440),(679924198342819,1359848396685639),(-5919981710178518,-5381801554707744),(-3739583090885509,-3399620991714099),(-6458161865649292,-6189071787913905),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33721 : AnnotatedLeaf := [⟨⟨19371402521357964,[2, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨34460767461256945,[2, 1, 11, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨18225424055313026,[0, 6, 2, 10, 1, 11, 3, 8, 4, 5, 12]⟩,(.rotate 1 .terminal)⟩]
def t33721 : CornerProof.Search := .done
def c33737 : Cut := ⟨33737,[(68384298269608258,69563337894946331),(343100530973379353,346637649849393573),(3537118876014220,5305678314021330),(0,2719696793371278),(-7803612254326228,-7534522176590841),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-679924198342820,0),(0,269090077735387)]⟩
def f33737 : AnnotatedLeaf := [⟨⟨38017420483639101,[0, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨26171744132899634,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨7868429421389200,[0, 2, 7, 1, 11, 5, 12]⟩,.terminal⟩]
def t33737 : CornerProof.Search := .done
def c33738 : Cut := ⟨33738,[(68384298269608258,69563337894946331),(344869090411386463,345753370130390018),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33738 : AnnotatedLeaf := [⟨⟨15275315196895553,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨40096715031675722,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16685563809356660,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33738 : CornerProof.Search := .done
def c33740 : Cut := ⟨33740,[(68384298269608258,70742377520284405),(343100530973379353,343984810692382908),(5305678314021330,7074237752028440),(679924198342819,1019886297514229),(-7534522176590841,-6458161865649292),(-3569602041299804,-3399620991714099),(-8610882487532389,-7534522176590841),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33740 : AnnotatedLeaf := [⟨⟨43550948664547397,[0, 9, 6, 2, 1, 11, 8, 4, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨3294652691586161,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨25211992681794377,[0, 6, 2, 10, 1, 3, 4, 12]⟩,(.rotate 1 .terminal)⟩]
def t33740 : CornerProof.Search := .done
def c33743 : Cut := ⟨33743,[(68384298269608258,70742377520284405),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-1359848396685640,0),(-8610882487532389,-6458161865649292),(0,1359848396685639),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]⟩
def f33743 : AnnotatedLeaf := [⟨⟨17221870899728012,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 4 .terminal)⟩,⟨⟨39875510683943052,[0, 6, 2, 7, 10, 1, 11, 8, 5, 4, 12]⟩,(.cut 1 6 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 2 6 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14960212454256871,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t33743 : CornerProof.Search := .done
def c33747 : Cut := ⟨33747,[(69563337894946331,70742377520284405),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(4079545190056917,4759469388399736),(-9687242798473938,-8610882487532389),(-1359848396685640,-679924198342820),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1076360310941549)]⟩
def f33747 : AnnotatedLeaf := [⟨⟨15275315196895553,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨40096715031675722,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨16685563809356660,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33747 : CornerProof.Search := .done
def c33751 : Cut := ⟨33751,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(4759469388399736,5439393586742556),(-9149062643003164,-8610882487532389),(-679924198342820,-339962099171410),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1167019572880367)]⟩
def f33751 : AnnotatedLeaf := [⟨⟨15275315196895553,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 2 .terminal)⟩,⟨⟨40096715031675722,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16685563809356660,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩]
def t33751 : CornerProof.Search := .done
def c33752 : Cut := ⟨33752,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(2719696793371278,3399620991714097),(-9687242798473938,-9149062643003164),(-2039772595028460,-1359848396685640),(-10225422953944712,-9687242798473938),(0,1359848396685639),(-3229080932824647,-1143672191836138)]⟩
def f33752 : AnnotatedLeaf := [⟨⟨32418120789868382,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨11307912639258226,[0, 6, 2, 10, 1, 8, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨28331560608801327,[0, 9, 6, 2, 7, 1, 11, 4, 5, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33752 : CornerProof.Search := .done
def c33753 : Cut := ⟨33753,[(70742377520284405,71921417145622478),(345753370130390018,346637649849393573),(5305678314021330,7074237752028440),(4759469388399736,5439393586742556),(-9687242798473938,-9149062643003164),(-679924198342820,-339962099171410),(-10763603109415486,-10225422953944712),(0,1359848396685639),(-3229080932824647,-1246916312573681)]⟩
def f33753 : AnnotatedLeaf := [⟨⟨15275315196895553,[0, 6, 2, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨40096715031675722,[0, 9, 6, 2, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨16685563809356660,[0, 9, 6, 2, 1, 11, 8, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) .terminal)⟩]
def t33753 : CornerProof.Search := .done
def c33761 : Cut := ⟨33761,[(70742377520284405,73100456770960552),(360786125353450453,367860363105478894),(14148475504056880,17685594380071100),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-15069044353181680,-12916323731298583),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195)]⟩
def f33761 : AnnotatedLeaf := [⟨⟨14752600906948327,[4, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31004153108445669,[4, 9, 2, 7, 10, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨26300840022533938,[0, 9, 2, 10, 1, 8]⟩,(.rotate 3 .terminal)⟩]
def t33761 : CornerProof.Search := .done
def c33766 : Cut := ⟨33766,[(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-4079545190056918,-2719696793371279),(-8610882487532389,-7534522176590841),(1359848396685639,2719696793371278),(-10763603109415486,-8610882487532389),(0,2719696793371278),(-2152720621883098,0)]⟩
def f33766 : AnnotatedLeaf := [⟨⟨36518576809095406,[0, 2, 7, 10, 1, 11, 8, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨3763404349689727,[0, 9, 2, 7, 1, 11, 8, 5, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨31775612879142801,[0, 9, 6, 2, 7, 1, 11, 3, 4, 12]⟩,(.cut 2 7 true (.side 2 true) (.cut 0 3 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩]
def t33766 : CornerProof.Search := .done
def c33790 : Cut := ⟨33790,[(74279496396298625,75458536021636699),(346637649849393573,350174768725407793),(6632097892526662,7074237752028440),(-1359848396685640,0),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-11839963420357035,-10763603109415486),(0,1359848396685639),(-4305441243766195,-2152720621883098)]⟩
def f33790 : AnnotatedLeaf := [⟨⟨13282381353042839,[0, 9, 2, 7, 10, 1, 8, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩,⟨⟨20710997024911622,[0, 9, 6, 2, 7, 1, 11, 8, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨38064215659973474,[0, 9, 2, 7, 1, 3, 5, 12]⟩,(.rotate 3 .terminal)⟩]
def t33790 : CornerProof.Search := .done
def c33794 : Cut := ⟨33794,[(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(13598483966856391,14958332363542030),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-2152720621883098,-1076360310941549)]⟩
def f33794 : AnnotatedLeaf := [⟨⟨45220268798650182,[0, 9, 6, 2, 7, 1, 8, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨26083729771121721,[0, 9, 6, 2, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨753595468156031,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33794 : CornerProof.Search := .done
def c33796 : Cut := ⟨33796,[(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(3537118876014220,7074237752028440),(12238635570170752,13598483966856391),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]⟩
def f33796 : AnnotatedLeaf := [⟨⟨8484026822610873,[0, 9, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36000809128863696,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨27572758086453366,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩]
def t33796 : CornerProof.Search := .done
def c33801 : Cut := ⟨33801,[(64847179393594037,66026219018932111),(339563412097365133,340447691816368688),(3537118876014220,7074237752028440),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-2719696793371279,0),(-8072702332061615,-7534522176590841),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33801 : AnnotatedLeaf := [⟨⟨15996578999067518,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10621489825417191,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨45439525213443225,[2, 7, 10, 1, 4, 12, 0, 9, 6]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t33801 : CornerProof.Search := .done
def c33804 : Cut := ⟨33804,[(65436699206263074,66026219018932111),(339563412097365133,343100530973379353),(0,3537118876014220),(13598483966856391,14278408165199210),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-169981049585705,0),(-4305441243766195,-2152720621883098)]⟩
def f33804 : AnnotatedLeaf := [⟨⟨8484026822610873,[0, 9, 2, 7, 1, 8, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨36000809128863696,[0, 9, 6, 2, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨27572758086453366,[0, 9, 6, 2, 7, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33804 : CornerProof.Search := .done
def c33812 : Cut := ⟨33812,[(66026219018932111,68384298269608258),(343100530973379353,346637649849393573),(0,7074237752028440),(0,1359848396685639),(-7534522176590841,-6458161865649292),(-4079545190056918,-2719696793371279),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]⟩
def f33812 : AnnotatedLeaf := [⟨⟨12049433549188597,[0, 6, 2, 7, 10, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨31752007748084698,[0, 6, 2, 7, 10, 1, 11, 4, 12]⟩,(.cut 2 7 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨28256152740654639,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33812 : CornerProof.Search := .done
def cuts : List Cut := [c33718,c33721,c33737,c33738,c33740,c33743,c33747,c33751,c33752,c33753,c33761,c33766,c33790,c33794,c33796,c33801,c33804,c33812]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33718,t33718,c33718.box),(f33721,t33721,c33721.box),(f33737,t33737,c33737.box),(f33738,t33738,c33738.box),(f33740,t33740,c33740.box),(f33743,t33743,c33743.box),(f33747,t33747,c33747.box),(f33751,t33751,c33751.box),(f33752,t33752,c33752.box),(f33753,t33753,c33753.box),(f33761,t33761,c33761.box),(f33766,t33766,c33766.box),(f33790,t33790,c33790.box),(f33794,t33794,c33794.box),(f33796,t33796,c33796.box),(f33801,t33801,c33801.box),(f33804,t33804,c33804.box),(f33812,t33812,c33812.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33718 : FifthStrict.CornerKernel.rawCheck f33718 t33718 c33718.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33718 : StrictCut c33718 := physical c33718 f33718 t33718 check33718
theorem check33721 : FifthStrict.CornerKernel.rawCheck f33721 t33721 c33721.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33721 : StrictCut c33721 := physical c33721 f33721 t33721 check33721
theorem check33737 : FifthStrict.CornerKernel.rawCheck f33737 t33737 c33737.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33737 : StrictCut c33737 := physical c33737 f33737 t33737 check33737
theorem check33738 : FifthStrict.CornerKernel.rawCheck f33738 t33738 c33738.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33738 : StrictCut c33738 := physical c33738 f33738 t33738 check33738
theorem check33740 : FifthStrict.CornerKernel.rawCheck f33740 t33740 c33740.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33740 : StrictCut c33740 := physical c33740 f33740 t33740 check33740
theorem check33743 : FifthStrict.CornerKernel.rawCheck f33743 t33743 c33743.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33743 : StrictCut c33743 := physical c33743 f33743 t33743 check33743
theorem check33747 : FifthStrict.CornerKernel.rawCheck f33747 t33747 c33747.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33747 : StrictCut c33747 := physical c33747 f33747 t33747 check33747
theorem check33751 : FifthStrict.CornerKernel.rawCheck f33751 t33751 c33751.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33751 : StrictCut c33751 := physical c33751 f33751 t33751 check33751
theorem check33752 : FifthStrict.CornerKernel.rawCheck f33752 t33752 c33752.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33752 : StrictCut c33752 := physical c33752 f33752 t33752 check33752
theorem check33753 : FifthStrict.CornerKernel.rawCheck f33753 t33753 c33753.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33753 : StrictCut c33753 := physical c33753 f33753 t33753 check33753
theorem check33761 : FifthStrict.CornerKernel.rawCheck f33761 t33761 c33761.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33761 : StrictCut c33761 := physical c33761 f33761 t33761 check33761
theorem check33766 : FifthStrict.CornerKernel.rawCheck f33766 t33766 c33766.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33766 : StrictCut c33766 := physical c33766 f33766 t33766 check33766
theorem check33790 : FifthStrict.CornerKernel.rawCheck f33790 t33790 c33790.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33790 : StrictCut c33790 := physical c33790 f33790 t33790 check33790
theorem check33794 : FifthStrict.CornerKernel.rawCheck f33794 t33794 c33794.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33794 : StrictCut c33794 := physical c33794 f33794 t33794 check33794
theorem check33796 : FifthStrict.CornerKernel.rawCheck f33796 t33796 c33796.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33796 : StrictCut c33796 := physical c33796 f33796 t33796 check33796
theorem check33801 : FifthStrict.CornerKernel.rawCheck f33801 t33801 c33801.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33801 : StrictCut c33801 := physical c33801 f33801 t33801 check33801
theorem check33804 : FifthStrict.CornerKernel.rawCheck f33804 t33804 c33804.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33804 : StrictCut c33804 := physical c33804 f33804 t33804 check33804
theorem check33812 : FifthStrict.CornerKernel.rawCheck f33812 t33812 c33812.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33812 : StrictCut c33812 := physical c33812 f33812 t33812 check33812
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33718
  · exact area33721
  · exact area33737
  · exact area33738
  · exact area33740
  · exact area33743
  · exact area33747
  · exact area33751
  · exact area33752
  · exact area33753
  · exact area33761
  · exact area33766
  · exact area33790
  · exact area33794
  · exact area33796
  · exact area33801
  · exact area33804
  · exact area33812
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0383
