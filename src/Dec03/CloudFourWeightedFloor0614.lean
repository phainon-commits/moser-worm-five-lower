import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0614
def c7035 : Cut := ⟨7035,[(70742377520284405,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-18357953355256130),(-9687242798473938,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]⟩
def f7035 : AnnotatedLeaf := [⟨⟨7257529333602060,[4, 9, 6, 2, 7, 10, 1, 3]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨10935814356976078,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩,⟨⟨13858106411169241,[4, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨12388155918849940,[4, 9, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩,⟨⟨27617988017330615,[4, 9, 6, 2, 10, 1, 11, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t7035 : CornerProof.Search := .done
def c7064 : Cut := ⟨7064,[(73100456770960552,74279496396298625),(345753370130390018,346637649849393573),(3537118876014220,7074237752028440),(-14278408165199213,-13938446066027803),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-10763603109415486,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]⟩
def f7064 : AnnotatedLeaf := [⟨⟨12241153430409269,[0, 9, 6, 2, 7, 10, 1, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9267407792398232,[0, 9, 6, 2, 7, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3957950914492521,[0, 6, 2, 7, 10, 1, 5, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨11202850338797155,[2, 7, 10, 1, 8, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩,⟨⟨35388231561830757,[2, 7, 10, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 12 true) .terminal .terminal))⟩]
def t7064 : CornerProof.Search := .done
def c7101 : Cut := ⟨7101,[(56593902016227524,58951981266903670),(141484755040568805,148558992792597245),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-15783343356544316,-10878787173485114),(-12916323731298583,-10627641238105021),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7101 : AnnotatedLeaf := [⟨⟨8050769665811901,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10555023767116442,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30602149514460147,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13871603447064389,[2, 10, 1, 4, 0, 8]⟩,(.rotate 3 .terminal)⟩,⟨⟨8978047643475055,[2, 5, 10, 1, 4, 0, 8]⟩,(.rotate 4 .terminal)⟩]
def t7101 : CornerProof.Search := .done
def c7102 : Cut := ⟨7102,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10544677006633512),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7102 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7102 : CornerProof.Search := .done
def c7105 : Cut := ⟨7105,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-12916323731298583,-9352319821961588),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7105 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7105 : CornerProof.Search := .done
def c7106 : Cut := ⟨7106,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16592026999457531,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7106 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7106 : CornerProof.Search := .done
def c7113 : Cut := ⟨7113,[(56593902016227524,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-10763603109415486),(-16318180760227671,-10878787173485114),(-12916323731298583,-10342325591632143),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7113 : AnnotatedLeaf := [⟨⟨8050769665811901,[0, 2, 1, 11, 6, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨10555023767116442,[0, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨30602149514460147,[0, 2, 1, 11, 6, 4]⟩,(.rotate 1 .terminal)⟩,⟨⟨13871603447064389,[2, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8978047643475055,[2, 5, 10, 1, 4, 0, 8]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩]
def t7113 : CornerProof.Search := .done
def c7117 : Cut := ⟨7117,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-16712776071514708,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7117 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7117 : CornerProof.Search := .done
def c7120 : Cut := ⟨7120,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-16318180760227671,-13598483966856393),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7120 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7120 : CornerProof.Search := .done
def c7121 : Cut := ⟨7121,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-16445353766793329,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7121 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩]
def t7121 : CornerProof.Search := .done
def c7125 : Cut := ⟨7125,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7125 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7125 : CornerProof.Search := .done
def c7129 : Cut := ⟨7129,[(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12764256267144701,-10763603109415486),(-20205003411430522,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-299278246469606)]⟩
def f7129 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7129 : CornerProof.Search := .done
def c7163 : Cut := ⟨7163,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-12378143575827809,-11839963420357035),(-19037877553598949,-16318180760227671),(-17127414923159336,-12916323731298583),(-2719696793371279,0),(-2152720621883098,-79171840297292)]⟩
def f7163 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7163 : CornerProof.Search := .done
def c7164 : Cut := ⟨7164,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11839963420357035,-11301783264886261),(-19037877553598949,-16318180760227671),(-16785960646323389,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7164 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7164 : CornerProof.Search := .done
def c7165 : Cut := ⟨7165,[(57772941641565597,58951981266903670),(148558992792597245,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-11301783264886261,-10763603109415486),(-19037877553598949,-16318180760227671),(-16368289611121645,-12916323731298583),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f7165 : AnnotatedLeaf := [⟨⟨9402049721968517,[8, 10, 1, 11, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14292083921928473,[8, 5, 10, 1, 11, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨6785429443371050,[0, 2, 10, 1, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨32573098339596958,[2, 10, 1, 11, 6, 4, 0]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩,⟨⟨9004932611062934,[8, 10, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩]
def t7165 : CornerProof.Search := .done
def c7181 : Cut := ⟨7181,[(0,4716158501352293),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-12238635570170754,-10878787173485114),(6458161865649291,7534522176590839),(-13598483966856393,-10878787173485114),(8072702332061613,8610882487532388),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f7181 : AnnotatedLeaf := [⟨⟨7208620529830284,[7, 0, 2, 5, 10, 1, 11, 4]⟩,.terminal⟩,⟨⟨175140450055154,[0, 2, 3, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨14140369986471312,[7, 0, 8, 3, 10, 1, 6, 4]⟩,.terminal⟩,⟨⟨10459600705482758,[0, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨40073862366088426,[0, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩]
def t7181 : CornerProof.Search := .done
def c7210 : Cut := ⟨7210,[(58951981266903670,60131020892241743),(328952055469322472,332489174345336692),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7210 : AnnotatedLeaf := [⟨⟨5561166314541802,[2, 7, 10, 1, 11, 5, 4, 0]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨15024977762745544,[0, 9, 2, 7, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨30961841640764380,[0, 9, 2, 7, 10, 1, 8, 5, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 3 true (.side 9 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨5072946642890659,[0, 9, 2, 7, 10, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩,⟨⟨15436661676985548,[0, 2, 7, 10, 1, 3, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩]
def t7210 : CornerProof.Search := .done
def c7220 : Cut := ⟨7220,[(58951981266903670,60131020892241743),(332489174345336692,336026293221350912),(3537118876014220,5305678314021330),(-5439393586742557,-4079545190056918),(-2152720621883098,-1076360310941549),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549),(-2719696793371279,-1359848396685640),(-538180155470775,0)]⟩
def f7220 : AnnotatedLeaf := [⟨⟨3637620901767497,[0, 9, 2, 7, 1, 11, 8, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 8 true) .terminal .terminal))⟩,⟨⟨16981362538725363,[0, 9, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨17939159500609687,[0, 9, 2, 7, 10, 1, 11, 3, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩,⟨⟨18034764939918457,[0, 2, 10, 1, 8, 5, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨15464686156906929,[0, 2, 10, 1, 3, 4]⟩,.terminal⟩]
def t7220 : CornerProof.Search := .done
def cuts : List Cut := [c7035,c7064,c7101,c7102,c7105,c7106,c7113,c7117,c7120,c7121,c7125,c7129,c7163,c7164,c7165,c7181,c7210,c7220]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f7035,t7035,c7035.box),(f7064,t7064,c7064.box),(f7101,t7101,c7101.box),(f7102,t7102,c7102.box),(f7105,t7105,c7105.box),(f7106,t7106,c7106.box),(f7113,t7113,c7113.box),(f7117,t7117,c7117.box),(f7120,t7120,c7120.box),(f7121,t7121,c7121.box),(f7125,t7125,c7125.box),(f7129,t7129,c7129.box),(f7163,t7163,c7163.box),(f7164,t7164,c7164.box),(f7165,t7165,c7165.box),(f7181,t7181,c7181.box),(f7210,t7210,c7210.box),(f7220,t7220,c7220.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check7035 : FifthStrict.CornerKernel.rawCheck f7035 t7035 c7035.box = true := check_of_batch batchCheckOK 0 rfl
theorem area7035 : StrictCut c7035 := physical c7035 f7035 t7035 check7035
theorem check7064 : FifthStrict.CornerKernel.rawCheck f7064 t7064 c7064.box = true := check_of_batch batchCheckOK 1 rfl
theorem area7064 : StrictCut c7064 := physical c7064 f7064 t7064 check7064
theorem check7101 : FifthStrict.CornerKernel.rawCheck f7101 t7101 c7101.box = true := check_of_batch batchCheckOK 2 rfl
theorem area7101 : StrictCut c7101 := physical c7101 f7101 t7101 check7101
theorem check7102 : FifthStrict.CornerKernel.rawCheck f7102 t7102 c7102.box = true := check_of_batch batchCheckOK 3 rfl
theorem area7102 : StrictCut c7102 := physical c7102 f7102 t7102 check7102
theorem check7105 : FifthStrict.CornerKernel.rawCheck f7105 t7105 c7105.box = true := check_of_batch batchCheckOK 4 rfl
theorem area7105 : StrictCut c7105 := physical c7105 f7105 t7105 check7105
theorem check7106 : FifthStrict.CornerKernel.rawCheck f7106 t7106 c7106.box = true := check_of_batch batchCheckOK 5 rfl
theorem area7106 : StrictCut c7106 := physical c7106 f7106 t7106 check7106
theorem check7113 : FifthStrict.CornerKernel.rawCheck f7113 t7113 c7113.box = true := check_of_batch batchCheckOK 6 rfl
theorem area7113 : StrictCut c7113 := physical c7113 f7113 t7113 check7113
theorem check7117 : FifthStrict.CornerKernel.rawCheck f7117 t7117 c7117.box = true := check_of_batch batchCheckOK 7 rfl
theorem area7117 : StrictCut c7117 := physical c7117 f7117 t7117 check7117
theorem check7120 : FifthStrict.CornerKernel.rawCheck f7120 t7120 c7120.box = true := check_of_batch batchCheckOK 8 rfl
theorem area7120 : StrictCut c7120 := physical c7120 f7120 t7120 check7120
theorem check7121 : FifthStrict.CornerKernel.rawCheck f7121 t7121 c7121.box = true := check_of_batch batchCheckOK 9 rfl
theorem area7121 : StrictCut c7121 := physical c7121 f7121 t7121 check7121
theorem check7125 : FifthStrict.CornerKernel.rawCheck f7125 t7125 c7125.box = true := check_of_batch batchCheckOK 10 rfl
theorem area7125 : StrictCut c7125 := physical c7125 f7125 t7125 check7125
theorem check7129 : FifthStrict.CornerKernel.rawCheck f7129 t7129 c7129.box = true := check_of_batch batchCheckOK 11 rfl
theorem area7129 : StrictCut c7129 := physical c7129 f7129 t7129 check7129
theorem check7163 : FifthStrict.CornerKernel.rawCheck f7163 t7163 c7163.box = true := check_of_batch batchCheckOK 12 rfl
theorem area7163 : StrictCut c7163 := physical c7163 f7163 t7163 check7163
theorem check7164 : FifthStrict.CornerKernel.rawCheck f7164 t7164 c7164.box = true := check_of_batch batchCheckOK 13 rfl
theorem area7164 : StrictCut c7164 := physical c7164 f7164 t7164 check7164
theorem check7165 : FifthStrict.CornerKernel.rawCheck f7165 t7165 c7165.box = true := check_of_batch batchCheckOK 14 rfl
theorem area7165 : StrictCut c7165 := physical c7165 f7165 t7165 check7165
theorem check7181 : FifthStrict.CornerKernel.rawCheck f7181 t7181 c7181.box = true := check_of_batch batchCheckOK 15 rfl
theorem area7181 : StrictCut c7181 := physical c7181 f7181 t7181 check7181
theorem check7210 : FifthStrict.CornerKernel.rawCheck f7210 t7210 c7210.box = true := check_of_batch batchCheckOK 16 rfl
theorem area7210 : StrictCut c7210 := physical c7210 f7210 t7210 check7210
theorem check7220 : FifthStrict.CornerKernel.rawCheck f7220 t7220 c7220.box = true := check_of_batch batchCheckOK 17 rfl
theorem area7220 : StrictCut c7220 := physical c7220 f7220 t7220 check7220
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area7035
  · exact area7064
  · exact area7101
  · exact area7102
  · exact area7105
  · exact area7106
  · exact area7113
  · exact area7117
  · exact area7120
  · exact area7121
  · exact area7125
  · exact area7129
  · exact area7163
  · exact area7164
  · exact area7165
  · exact area7181
  · exact area7210
  · exact area7220
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0614
