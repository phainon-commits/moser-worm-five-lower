import Dec03.TerminalFourNative

open MoserWorm WormCoverage WormCoverage.TerminalCuts
open MoserWorm.LowerBound.Certificate.Chord
open FifthStrict.TerminalFourNative
set_option maxHeartbeats 0
set_option maxRecDepth 32768
namespace FifthStrict.CloudFourWeightedFloor0628
def c10996 : Cut := ⟨10996,[(66026219018932111,70742377520284405),(340889831675870465,341331971535372243),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-5439393586742557,-4079545190056918),(-2152720621883098,0)]⟩
def f10996 : AnnotatedLeaf := [⟨⟨4553896327858231,[9, 6, 2, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨1755701435492110,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩,⟨⟨2704587466118441,[0, 6, 2, 7, 10, 1, 3, 4]⟩,.terminal⟩,⟨⟨57083712200998357,[0, 6, 2, 7, 1, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨5959696607460794,[4, 0, 6, 2, 10, 1, 8]⟩,(.rotate 1 .terminal)⟩]
def t10996 : CornerProof.Search := .done
def c10997 : Cut := ⟨10997,[(66026219018932111,70742377520284405),(340889831675870465,341331971535372243),(0,3537118876014220),(-14958332363542032,-13598483966856393),(-5919981710178518,-5381801554707744),(-16318180760227671,-14958332363542032),(-8610882487532389,-6458161865649292),(-4079545190056918,-2719696793371279),(-2152720621883098,0)]⟩
def f10997 : AnnotatedLeaf := [⟨⟨6589103268210351,[0, 6, 2, 7, 10, 1, 4]⟩,.terminal⟩,⟨⟨1886194425401173,[0, 6, 2, 10, 1, 3, 5, 12]⟩,(.rotate 1 .terminal)⟩,⟨⟨9685456130429766,[0, 9, 6, 2, 10, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨28428413264673739,[0, 9, 6, 2, 7, 1, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨25468426949212905,[0, 6, 2, 7, 10, 1, 11, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩]
def t10997 : CornerProof.Search := .done
def c11070 : Cut := ⟨11070,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]⟩
def f11070 : AnnotatedLeaf := [⟨⟨3598525409202398,[2, 10, 1, 3, 4, 0, 9, 6]⟩,(.rotate 3 .terminal)⟩,⟨⟨25491677582400019,[0, 9, 6, 2, 7, 10, 1, 11, 3, 8, 5]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 2 true (.side 1 true) .terminal (.cut 2 5 true (.side 5 true) .terminal .terminal)))⟩,⟨⟨8539244637518975,[0, 6, 2, 7, 10, 1, 8, 4]⟩,.terminal⟩,⟨⟨23578757209630039,[0, 9, 6, 2, 7, 10, 1, 3, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 4 true (.side 1 true) .terminal .terminal))⟩,⟨⟨10849389199176502,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩]
def t11070 : CornerProof.Search := .done
def c11071 : Cut := ⟨11071,[(71921417145622478,73100456770960552),(344869090411386463,346637649849393573),(3537118876014220,7074237752028440),(-8159090380113836,-5439393586742557),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-9149062643003164,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]⟩
def f11071 : AnnotatedLeaf := [⟨⟨4470108987043924,[0, 9, 6, 2, 1, 3, 5, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨32706778291019430,[6, 2, 7, 10, 1, 11, 8, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 0 2 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10307110324849867,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14446264042681953,[0, 9, 6, 2, 7, 1, 3, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩,⟨⟨10127332392332760,[0, 9, 6, 2, 7, 10, 1, 8, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) (.cut 2 5 true (.side 5 true) .terminal .terminal))⟩]
def t11071 : CornerProof.Search := .done
def c11082 : Cut := ⟨11082,[(56593902016227524,58951981266903670),(28296951008113761,35371188760142201),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11082 : AnnotatedLeaf := [⟨⟨20120577615658564,[4, 0, 5, 1, 11]⟩,.terminal⟩,⟨⟨8881440873980045,[0, 5, 2, 6, 10, 1, 4]⟩,.terminal⟩,⟨⟨3317280649588887,[9, 5, 2, 1, 12]⟩,.terminal⟩,⟨⟨32075679259500316,[5, 2, 10, 1, 7, 4, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨7662615639200122,[0, 5, 2, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩]
def t11082 : CornerProof.Search := .done
def c11113 : Cut := ⟨11113,[(58362461454234633,58951981266903670),(31834069884127981,35371188760142201),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-8610882487532389,-7534522176590841),(-21757574346970227,-19037877553598949),(-12505123468041445,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]⟩
def f11113 : AnnotatedLeaf := [⟨⟨1741391519647819,[4, 0, 5, 1, 11]⟩,.terminal⟩,⟨⟨14582405049171196,[4, 0, 5, 10, 1]⟩,.terminal⟩,⟨⟨19630264547394228,[4, 0, 5, 10, 1, 11, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨27818466411672168,[4, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8285066510042523,[9, 5, 10, 1, 12]⟩,.terminal⟩]
def t11113 : CornerProof.Search := .done
def c11114 : Cut := ⟨11114,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11114 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11114 : CornerProof.Search := .done
def c11116 : Cut := ⟨11116,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11116 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11116 : CornerProof.Search := .done
def c11117 : Cut := ⟨11117,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(13598483966856391,14958332363542030),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11117 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.rotate 3 .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.rotate 4 .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11117 : CornerProof.Search := .done
def c11120 : Cut := ⟨11120,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11120 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11120 : CornerProof.Search := .done
def c11121 : Cut := ⟨11121,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11121 : AnnotatedLeaf := [⟨⟨2938241495308008,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23277980862201627,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3708248440794148,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20976100444199267,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21157022795424884,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11121 : CornerProof.Search := .done
def c11122 : Cut := ⟨11122,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11122 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11122 : CornerProof.Search := .done
def c11123 : Cut := ⟨11123,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-8610882487532389,-7534522176590841),(4079545190056917,5439393586742556),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11123 : AnnotatedLeaf := [⟨⟨2938241495308008,[0, 9, 2, 10, 1, 7, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨23277980862201627,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3708248440794148,[0, 9, 5, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨20976100444199267,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨21157022795424884,[0, 9, 2, 10, 1, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩]
def t11123 : CornerProof.Search := .done
def c11124 : Cut := ⟨11124,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-10763603109415486,-9687242798473938),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11124 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11124 : CornerProof.Search := .done
def c11125 : Cut := ⟨11125,[(61310060517579817,62489100142917890),(84890853024341283,88427971900355503),(5305678314021330,7074237752028440),(14958332363542030,16318180760227669),(-7534522176590841,-6458161865649292),(2719696793371278,4079545190056917),(-9687242798473938,-8610882487532389),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11125 : AnnotatedLeaf := [⟨⟨3113974330668608,[0, 9, 2, 10, 1, 7]⟩,(.rotate 5 .terminal)⟩,⟨⟨17325490584645681,[0, 9, 2, 10, 1, 11, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨1660753955830201,[0, 9, 8, 2, 10, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3890419189836472,[0, 9, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩,⟨⟨46066955976946971,[0, 9, 8, 5, 10, 1, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩]
def t11125 : CornerProof.Search := .done
def c11131 : Cut := ⟨11131,[(61899580330248853,62489100142917890),(84890853024341283,86659412462348393),(5305678314021330,5747818173523107),(13598483966856391,14958332363542030),(-8610882487532389,-7534522176590841),(2719696793371278,4079545190056917),(-11839963420357035,-10763603109415486),(2719696793371278,3399620991714097),(-3229080932824647,-2152720621883098)]⟩
def f11131 : AnnotatedLeaf := [⟨⟨2938241495308008,[0, 9, 2, 10, 1, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨23277980862201627,[0, 9, 2, 10, 1, 11, 7, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨3708248440794148,[0, 9, 5, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩,⟨⟨20976100444199267,[0, 9, 8, 5, 10, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩,⟨⟨21157022795424884,[0, 9, 2, 10, 1, 4, 12]⟩,(.rotate 3 .terminal)⟩]
def t11131 : CornerProof.Search := .done
def c11138 : Cut := ⟨11138,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(8610882487532388,9687242798473936),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11138 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 0 2 true (.side 8 true) .terminal (.cut 2 4 true (.side 1 true) .terminal .terminal)) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11138 : CornerProof.Search := .done
def c11139 : Cut := ⟨11139,[(0,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-5439393586742557,-4079545190056918),(8610882487532388,9687242798473936),(-6799241983428197,-5439393586742557),(9687242798473936,10763603109415485),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]⟩
def f11139 : AnnotatedLeaf := [⟨⟨11518972851709512,[0, 9, 2, 3, 10, 1, 11, 6, 4, 7]⟩,(.cut 2 7 true (.side 3 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨625092566634809,[0, 9, 8, 10, 1, 6, 4, 7]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3890791727597648,[0, 8, 5, 3, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 0 6 true (.side 8 true) (.cut 1 6 true (.side 5 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal) (.cut 0 3 true (.side 6 true) .terminal .terminal))⟩,⟨⟨12963026275607196,[0, 9, 2, 5, 10, 1, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩,⟨⟨43059710616378768,[0, 9, 8, 5, 10, 1, 11, 6, 4, 7, 12]⟩,(.cut 2 7 true (.side 5 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) (.cut 0 3 true (.side 4 true) .terminal .terminal))⟩]
def t11139 : CornerProof.Search := .done
def cuts : List Cut := [c10996,c10997,c11070,c11071,c11082,c11113,c11114,c11116,c11117,c11120,c11121,c11122,c11123,c11124,c11125,c11131,c11138,c11139]
private def batchRows : List (AnnotatedLeaf × CornerProof.Search × Box) := [(f10996,t10996,c10996.box),(f10997,t10997,c10997.box),(f11070,t11070,c11070.box),(f11071,t11071,c11071.box),(f11082,t11082,c11082.box),(f11113,t11113,c11113.box),(f11114,t11114,c11114.box),(f11116,t11116,c11116.box),(f11117,t11117,c11117.box),(f11120,t11120,c11120.box),(f11121,t11121,c11121.box),(f11122,t11122,c11122.box),(f11123,t11123,c11123.box),(f11124,t11124,c11124.box),(f11125,t11125,c11125.box),(f11131,t11131,c11131.box),(f11138,t11138,c11138.box),(f11139,t11139,c11139.box)]
private theorem batchCheckOK : checkBatch batchRows = true := by native_decide
theorem check10996 : FifthStrict.CornerKernel.rawCheck f10996 t10996 c10996.box = true := check_of_batch batchCheckOK 0 rfl
theorem area10996 : StrictCut c10996 := physical c10996 f10996 t10996 check10996
theorem check10997 : FifthStrict.CornerKernel.rawCheck f10997 t10997 c10997.box = true := check_of_batch batchCheckOK 1 rfl
theorem area10997 : StrictCut c10997 := physical c10997 f10997 t10997 check10997
theorem check11070 : FifthStrict.CornerKernel.rawCheck f11070 t11070 c11070.box = true := check_of_batch batchCheckOK 2 rfl
theorem area11070 : StrictCut c11070 := physical c11070 f11070 t11070 check11070
theorem check11071 : FifthStrict.CornerKernel.rawCheck f11071 t11071 c11071.box = true := check_of_batch batchCheckOK 3 rfl
theorem area11071 : StrictCut c11071 := physical c11071 f11071 t11071 check11071
theorem check11082 : FifthStrict.CornerKernel.rawCheck f11082 t11082 c11082.box = true := check_of_batch batchCheckOK 4 rfl
theorem area11082 : StrictCut c11082 := physical c11082 f11082 t11082 check11082
theorem check11113 : FifthStrict.CornerKernel.rawCheck f11113 t11113 c11113.box = true := check_of_batch batchCheckOK 5 rfl
theorem area11113 : StrictCut c11113 := physical c11113 f11113 t11113 check11113
theorem check11114 : FifthStrict.CornerKernel.rawCheck f11114 t11114 c11114.box = true := check_of_batch batchCheckOK 6 rfl
theorem area11114 : StrictCut c11114 := physical c11114 f11114 t11114 check11114
theorem check11116 : FifthStrict.CornerKernel.rawCheck f11116 t11116 c11116.box = true := check_of_batch batchCheckOK 7 rfl
theorem area11116 : StrictCut c11116 := physical c11116 f11116 t11116 check11116
theorem check11117 : FifthStrict.CornerKernel.rawCheck f11117 t11117 c11117.box = true := check_of_batch batchCheckOK 8 rfl
theorem area11117 : StrictCut c11117 := physical c11117 f11117 t11117 check11117
theorem check11120 : FifthStrict.CornerKernel.rawCheck f11120 t11120 c11120.box = true := check_of_batch batchCheckOK 9 rfl
theorem area11120 : StrictCut c11120 := physical c11120 f11120 t11120 check11120
theorem check11121 : FifthStrict.CornerKernel.rawCheck f11121 t11121 c11121.box = true := check_of_batch batchCheckOK 10 rfl
theorem area11121 : StrictCut c11121 := physical c11121 f11121 t11121 check11121
theorem check11122 : FifthStrict.CornerKernel.rawCheck f11122 t11122 c11122.box = true := check_of_batch batchCheckOK 11 rfl
theorem area11122 : StrictCut c11122 := physical c11122 f11122 t11122 check11122
theorem check11123 : FifthStrict.CornerKernel.rawCheck f11123 t11123 c11123.box = true := check_of_batch batchCheckOK 12 rfl
theorem area11123 : StrictCut c11123 := physical c11123 f11123 t11123 check11123
theorem check11124 : FifthStrict.CornerKernel.rawCheck f11124 t11124 c11124.box = true := check_of_batch batchCheckOK 13 rfl
theorem area11124 : StrictCut c11124 := physical c11124 f11124 t11124 check11124
theorem check11125 : FifthStrict.CornerKernel.rawCheck f11125 t11125 c11125.box = true := check_of_batch batchCheckOK 14 rfl
theorem area11125 : StrictCut c11125 := physical c11125 f11125 t11125 check11125
theorem check11131 : FifthStrict.CornerKernel.rawCheck f11131 t11131 c11131.box = true := check_of_batch batchCheckOK 15 rfl
theorem area11131 : StrictCut c11131 := physical c11131 f11131 t11131 check11131
theorem check11138 : FifthStrict.CornerKernel.rawCheck f11138 t11138 c11138.box = true := check_of_batch batchCheckOK 16 rfl
theorem area11138 : StrictCut c11138 := physical c11138 f11138 t11138 check11138
theorem check11139 : FifthStrict.CornerKernel.rawCheck f11139 t11139 c11139.box = true := check_of_batch batchCheckOK 17 rfl
theorem area11139 : StrictCut c11139 := physical c11139 f11139 t11139 check11139
theorem covers (c : Cut) (h : c ∈ cuts) : StrictCut c := by
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact area10996
  · exact area10997
  · exact area11070
  · exact area11071
  · exact area11082
  · exact area11113
  · exact area11114
  · exact area11116
  · exact area11117
  · exact area11120
  · exact area11121
  · exact area11122
  · exact area11123
  · exact area11124
  · exact area11125
  · exact area11131
  · exact area11138
  · exact area11139
#print axioms covers
end FifthStrict.CloudFourWeightedFloor0628
