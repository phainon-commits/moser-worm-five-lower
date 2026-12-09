import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0377
def c33106 : Cut := ⟨33106,[(63668139768255964,64847179393594037),(335142013502347357,336026293221350912),(3537118876014220,7074237752028440),(2379734694199868,2719696793371278),(-4843621399236970,-4305441243766195),(-2719696793371279,-1359848396685640),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-2152720621883098,-1076360310941549)]⟩
def f33106 : AnnotatedLeaf := [⟨⟨35462362648525357,[0, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨5816289967666810,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨30778941421735767,[0, 6, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t33106 : CornerProof.Search := .done
def c33126 : Cut := ⟨33126,[(66026219018932111,68384298269608258),(336026293221350912,339563412097365133),(3537118876014220,10611356628042660),(1359848396685639,2719696793371278),(-5381801554707744,-4305441243766195),(-4079545190056918,-2719696793371279),(-6458161865649292,-5381801554707744),(0,1359848396685639),(-2152720621883098,0)]⟩
def f33126 : AnnotatedLeaf := [⟨⟨41778528725833165,[0, 6, 2, 1, 11, 3, 5]⟩,(.rotate 1 .terminal)⟩,⟨⟨29219287686266986,[0, 6, 2, 10, 1, 11, 3, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1059777625827783,[0, 9, 6, 2, 7, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩]
def t33126 : CornerProof.Search := .done
def c33131 : Cut := ⟨33131,[(56593902016227524,61310060517579817),(336026293221350912,339563412097365133),(7074237752028440,14148475504056880),(0,5439393586742556),(-6458161865649292,-4305441243766195),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]⟩
def f33131 : AnnotatedLeaf := [⟨⟨31316731570190877,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨25216323487306913,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨15524538980430144,[0, 9, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t33131 : CornerProof.Search := .done
def c33134 : Cut := ⟨33134,[(56593902016227524,66026219018932111),(318340698841279812,321877817717294032),(0,7074237752028440),(9518938776799473,10878787173485113),(-5381801554707744,-4305441243766195),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33134 : AnnotatedLeaf := [⟨⟨16707846899736948,[0, 6, 2, 7, 1, 3, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨24101961827925936,[0, 6, 2, 7, 1, 3, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨31247785310265050,[0, 2, 7, 1, 5]⟩,.terminal⟩]
def t33134 : CornerProof.Search := .done
def c33136 : Cut := ⟨33136,[(56593902016227524,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-6996342021120067,-6458161865649292),(2719696793371278,4079545190056917),(-6458161865649292,-5919981710178518),(-5439393586742557,0),(-4305441243766195,0)]⟩
def f33136 : AnnotatedLeaf := [⟨⟨25337935618384206,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨26737433309872448,[0, 2, 7, 1, 8, 5]⟩,.terminal⟩,⟨⟨19982225109671281,[0, 2, 1, 5]⟩,.terminal⟩]
def t33136 : CornerProof.Search := .done
def c33139 : Cut := ⟨33139,[(56593902016227524,75458536021636699),(337794852659358022,339563412097365133),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]⟩
def f33139 : AnnotatedLeaf := [⟨⟨5036345271156523,[9, 6, 2, 3, 4, 0]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨722718717053185,[9, 6, 2, 3, 11, 4, 5, 0]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨66298530049718226,[2, 7, 1, 5, 9, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t33139 : CornerProof.Search := .done
def c33140 : Cut := ⟨33140,[(58362461454234633,58951981266903670),(318340698841279812,325414936593308252),(0,7074237752028440),(10878787173485113,13598483966856391),(-5919981710178518,-5381801554707744),(5439393586742556,8159090380113834),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33140 : AnnotatedLeaf := [⟨⟨46507551775403911,[0, 9, 2, 7, 1, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨24851311446468471,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨698730816055553,[0, 9, 2, 7, 1, 3, 4]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩]
def t33140 : CornerProof.Search := .done
def c33142 : Cut := ⟨33142,[(58951981266903670,61310060517579817),(311266461089251372,318340698841279812),(0,7074237752028440),(8839014578456653,9518938776799473),(-4305441243766195,-3229080932824647),(-2719696793371279,0),(-8610882487532389,-5474979950134127),(0,5439393586742556),(-4305441243766195,0)]⟩
def f33142 : AnnotatedLeaf := [⟨⟨6823577670403452,[0, 2, 10, 1, 3, 5]⟩,.terminal⟩,⟨⟨7553091634747195,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨57680924732777288,[0, 6, 2, 1, 3, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33142 : CornerProof.Search := .done
def c33157 : Cut := ⟨33157,[(61310060517579817,62489100142917890),(332489174345336692,334257733783343802),(3537118876014220,5305678314021330),(1359848396685639,2039772595028458),(-4305441243766195,-3767261088295421),(-2039772595028460,0),(-5381801554707744,-4305441243766195),(0,679924198342819),(-1614540466412324,-1076360310941549)]⟩
def f33157 : AnnotatedLeaf := [⟨⟨29240821161518032,[0, 2, 7, 10, 1, 11, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨21170859748148471,[0, 9, 6, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨21645913128261432,[0, 2, 7, 10, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t33157 : CornerProof.Search := .done
def c33168 : Cut := ⟨33168,[(61310060517579817,63668139768255964),(334257733783343802,336026293221350912),(0,3537118876014220),(5439393586742556,6119317785085375),(-5381801554707744,-4305441243766195),(0,1359848396685639),(-5650891632443131,-5381801554707744),(-169981049585705,0),(-2152720621883098,0)]⟩
def f33168 : AnnotatedLeaf := [⟨⟨35927320831296145,[0, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨9396103024905349,[0, 6, 2, 10, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨26734170181726440,[0, 6, 2, 7, 1, 3, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩]
def t33168 : CornerProof.Search := .done
def c33178 : Cut := ⟨33178,[(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,14148475504056880),(4079545190056917,5439393586742556),(-4305441243766195,-3229080932824647),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33178 : AnnotatedLeaf := [⟨⟨32045136311248732,[0, 9, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨8824056448755095,[0, 9, 2, 7, 1, 11, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨31188401277924107,[0, 9, 6, 2, 1, 11, 3, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t33178 : CornerProof.Search := .done
def c33179 : Cut := ⟨33179,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33179 : AnnotatedLeaf := [⟨⟨753906109197834,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1551416142089069,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨69752271786641031,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33179 : CornerProof.Search := .done
def c33180 : Cut := ⟨33180,[(61310060517579817,66026219018932111),(335142013502347357,336026293221350912),(0,7074237752028440),(4079545190056917,5439393586742556),(-5919981710178518,-5381801554707744),(1359848396685639,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33180 : AnnotatedLeaf := [⟨⟨753906109197834,[0, 6, 2, 7, 1, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨1551416142089069,[0, 6, 2, 7, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨69752271786641031,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩]
def t33180 : CornerProof.Search := .done
def c33184 : Cut := ⟨33184,[(62489100142917890,63668139768255964),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(12238635570170752,12918559768513571),(-5919981710178518,-5381801554707744),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f33184 : AnnotatedLeaf := [⟨⟨14277230113608683,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2721822780625773,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨55058541143693479,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t33184 : CornerProof.Search := .done
def c33193 : Cut := ⟨33193,[(63668139768255964,64847179393594037),(309497901651244261,310382181370247816),(3537118876014220,7074237752028440),(13258521867684981,13598483966856391),(-6458161865649292,-5919981710178518),(4079545190056917,5439393586742556),(-10763603109415486,-9972635546572435),(1359848396685639,4079545190056917),(-2152720621883098,-1076360310941549)]⟩
def f33193 : AnnotatedLeaf := [⟨⟨14277230113608683,[0, 7, 10, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2721822780625773,[0, 9, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨55058541143693479,[0, 9, 7, 10, 1, 3, 5, 12]⟩,(.rotate 5 .terminal)⟩]
def t33193 : CornerProof.Search := .done
def c33199 : Cut := ⟨33199,[(64847179393594037,66026219018932111),(336026293221350912,339563412097365133),(0,7074237752028440),(679924198342819,1359848396685639),(-5381801554707744,-4305441243766195),(0,679924198342819),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f33199 : AnnotatedLeaf := [⟨⟨24113101427561041,[0, 9, 2, 7, 1, 8, 5, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨3110734621240663,[0, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨44833757989126230,[0, 2, 7, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩]
def t33199 : CornerProof.Search := .done
def c33205 : Cut := ⟨33205,[(66026219018932111,75458536021636699),(318340698841279812,321877817717294032),(0,14148475504056880),(16318180760227669,21757574346970226),(-9687242798473938,-8610882487532389),(5439393586742556,10878787173485113),(-12916323731298583,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]⟩
def f33205 : AnnotatedLeaf := [⟨⟨3394340632631737,[2, 3, 5, 0, 6]⟩,.terminal⟩,⟨⟨17296395907197383,[0, 6, 2, 1, 5]⟩,.terminal⟩,⟨⟨51366857498098815,[2, 7, 1, 5, 0, 6]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩]
def t33205 : CornerProof.Search := .done
def c33213 : Cut := ⟨33213,[(56593902016227524,58951981266903670),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(13598483966856391,16318180760227669),(-6458161865649292,-4305441243766195),(6799241983428195,7479166181771014),(-6458161865649292,-5919981710178518),(1359848396685639,2719696793371278),(-2152720621883098,0)]⟩
def f33213 : AnnotatedLeaf := [⟨⟨19714237729297456,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨40055018328424923,[0, 9, 2, 7, 10, 1, 4, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨12288337980205556,[0, 6, 2, 10, 3, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩]
def t33213 : CornerProof.Search := .done
def cuts : List Cut := [c33106,c33126,c33131,c33134,c33136,c33139,c33140,c33142,c33157,c33168,c33178,c33179,c33180,c33184,c33193,c33199,c33205,c33213]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f33106,t33106,c33106.box),(f33126,t33126,c33126.box),(f33131,t33131,c33131.box),(f33134,t33134,c33134.box),(f33136,t33136,c33136.box),(f33139,t33139,c33139.box),(f33140,t33140,c33140.box),(f33142,t33142,c33142.box),(f33157,t33157,c33157.box),(f33168,t33168,c33168.box),(f33178,t33178,c33178.box),(f33179,t33179,c33179.box),(f33180,t33180,c33180.box),(f33184,t33184,c33184.box),(f33193,t33193,c33193.box),(f33199,t33199,c33199.box),(f33205,t33205,c33205.box),(f33213,t33213,c33213.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check33106 : FifthStrict.CornerKernel.rawCheck f33106 t33106 c33106.box = true := check_of_batch batchCheckOK 0 rfl
theorem area33106 : StrictCut c33106 := physical c33106 f33106 t33106 check33106
theorem check33126 : FifthStrict.CornerKernel.rawCheck f33126 t33126 c33126.box = true := check_of_batch batchCheckOK 1 rfl
theorem area33126 : StrictCut c33126 := physical c33126 f33126 t33126 check33126
theorem check33131 : FifthStrict.CornerKernel.rawCheck f33131 t33131 c33131.box = true := check_of_batch batchCheckOK 2 rfl
theorem area33131 : StrictCut c33131 := physical c33131 f33131 t33131 check33131
theorem check33134 : FifthStrict.CornerKernel.rawCheck f33134 t33134 c33134.box = true := check_of_batch batchCheckOK 3 rfl
theorem area33134 : StrictCut c33134 := physical c33134 f33134 t33134 check33134
theorem check33136 : FifthStrict.CornerKernel.rawCheck f33136 t33136 c33136.box = true := check_of_batch batchCheckOK 4 rfl
theorem area33136 : StrictCut c33136 := physical c33136 f33136 t33136 check33136
theorem check33139 : FifthStrict.CornerKernel.rawCheck f33139 t33139 c33139.box = true := check_of_batch batchCheckOK 5 rfl
theorem area33139 : StrictCut c33139 := physical c33139 f33139 t33139 check33139
theorem check33140 : FifthStrict.CornerKernel.rawCheck f33140 t33140 c33140.box = true := check_of_batch batchCheckOK 6 rfl
theorem area33140 : StrictCut c33140 := physical c33140 f33140 t33140 check33140
theorem check33142 : FifthStrict.CornerKernel.rawCheck f33142 t33142 c33142.box = true := check_of_batch batchCheckOK 7 rfl
theorem area33142 : StrictCut c33142 := physical c33142 f33142 t33142 check33142
theorem check33157 : FifthStrict.CornerKernel.rawCheck f33157 t33157 c33157.box = true := check_of_batch batchCheckOK 8 rfl
theorem area33157 : StrictCut c33157 := physical c33157 f33157 t33157 check33157
theorem check33168 : FifthStrict.CornerKernel.rawCheck f33168 t33168 c33168.box = true := check_of_batch batchCheckOK 9 rfl
theorem area33168 : StrictCut c33168 := physical c33168 f33168 t33168 check33168
theorem check33178 : FifthStrict.CornerKernel.rawCheck f33178 t33178 c33178.box = true := check_of_batch batchCheckOK 10 rfl
theorem area33178 : StrictCut c33178 := physical c33178 f33178 t33178 check33178
theorem check33179 : FifthStrict.CornerKernel.rawCheck f33179 t33179 c33179.box = true := check_of_batch batchCheckOK 11 rfl
theorem area33179 : StrictCut c33179 := physical c33179 f33179 t33179 check33179
theorem check33180 : FifthStrict.CornerKernel.rawCheck f33180 t33180 c33180.box = true := check_of_batch batchCheckOK 12 rfl
theorem area33180 : StrictCut c33180 := physical c33180 f33180 t33180 check33180
theorem check33184 : FifthStrict.CornerKernel.rawCheck f33184 t33184 c33184.box = true := check_of_batch batchCheckOK 13 rfl
theorem area33184 : StrictCut c33184 := physical c33184 f33184 t33184 check33184
theorem check33193 : FifthStrict.CornerKernel.rawCheck f33193 t33193 c33193.box = true := check_of_batch batchCheckOK 14 rfl
theorem area33193 : StrictCut c33193 := physical c33193 f33193 t33193 check33193
theorem check33199 : FifthStrict.CornerKernel.rawCheck f33199 t33199 c33199.box = true := check_of_batch batchCheckOK 15 rfl
theorem area33199 : StrictCut c33199 := physical c33199 f33199 t33199 check33199
theorem check33205 : FifthStrict.CornerKernel.rawCheck f33205 t33205 c33205.box = true := check_of_batch batchCheckOK 16 rfl
theorem area33205 : StrictCut c33205 := physical c33205 f33205 t33205 check33205
theorem check33213 : FifthStrict.CornerKernel.rawCheck f33213 t33213 c33213.box = true := check_of_batch batchCheckOK 17 rfl
theorem area33213 : StrictCut c33213 := physical c33213 f33213 t33213 check33213
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area33106
  · exact area33126
  · exact area33131
  · exact area33134
  · exact area33136
  · exact area33139
  · exact area33140
  · exact area33142
  · exact area33157
  · exact area33168
  · exact area33178
  · exact area33179
  · exact area33180
  · exact area33184
  · exact area33193
  · exact area33199
  · exact area33205
  · exact area33213
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0377
